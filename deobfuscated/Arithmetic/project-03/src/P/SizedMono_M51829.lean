module
public import P.DedekindIntegralityCondition_M09629
public import P.SublatticeShiftAndTailConditions_M68273

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel
  IntermediateNumberField_2

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

private theorem abc_height_nonneg (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem binary_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abc_height_nonneg _

end number_field_zeta_condition

private theorem lt_encard_diff {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem lt_prime_power_window_2 (hG : Num_100 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem prime_window_le_iterate (hG : Num_100 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_prime_power_window_2 hG _).le

private theorem iterate_mono_of_prime_power_window_2 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := prime_window_le_iterate hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem le_prime_window_iterate (hG : Num_100 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_prime_power_window_2 hG _))

private theorem arithmetic_family_of_stabilizer_bounds (hG : Num_100 G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (iterate_mono_of_prime_power_window_2 hG hij hb)

private theorem shifted_power_le_next_iterate (hG : Num_100 G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem add_le_iterate_max_succ_2 (hG : Num_100 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := arithmetic_family_of_stabilizer_bounds hG hx (le_max_left i j) le_rfl
  have hy' := arithmetic_family_of_stabilizer_bounds hG hy (le_max_right i j) le_rfl
  have h := shifted_power_le_next_iterate hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem monomial_circuit_mul (hG : Num_100 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := arithmetic_family_of_stabilizer_bounds hG hx (le_max_left i j) le_rfl
  have hy' := arithmetic_family_of_stabilizer_bounds hG hy (le_max_right i j) le_rfl
  have h := shifted_power_le_next_iterate hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem map_le_iterate_succ (hG : Num_100 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem submodule_limit_model_mono_1 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : SubmoduleLimitModel F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

private theorem sized_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : Med_100 F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : Sized_1 𝓑 P y g H) (hg : g ≤ g') :
    Sized_1 𝓑 P y g' H where
  has_100 := h.has_100
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  degree_le_card_standard_monomials := fun l => (h.degree_le_card_standard_monomials l).trans hg
  basis := fun l => ⟨submodule_limit_model_mono_1 (h.basis l).1 hg le_rfl, submodule_limit_model_mono_1 (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem quotient_size_mono_1 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : Quo_100 g w x) (hg : g ≤ g') : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, analytic_polynomial_condition_of_special_linear, he⟩

private theorem local_value_height_estimate {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : Med_100 F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : poi_100 F K}
    (hT : SublatticeShiftAndTailConditions 𝓑 y t₀ y₀ a H₁ O) (h_loc_19600 : ht (value_1 O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (h_le_3915 : 0 ≤ H₁) :
    Int_103 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, dif_105, -, hmem, hy, h_arg_13914, hτ, -, -⟩ := hT
  refine ⟨hD, dif_105, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have h_loc_2638 := abc_height_nonneg (value_1 O 𝓑.t)
  have h_ne_zero_346 := abc_height_nonneg (value_1 O y)
  have exists_minor_with_bounded_coordinates_1 : ht (value_1 O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (value_1 O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have log_product_ratio_le_matrix_bound : ht (value_1 O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (value_1 O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have sum_finite_place_le_height : 1 + H₁ + ht (value_1 O 𝓑.t) + ht (value_1 O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have nor_101 : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(h_arg_13914 l).1]
  · nlinarith [(h_arg_13914 l).2]

end Arith

private theorem genus_parameter_bound_1 {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ h_loc_2858 c₆ k₂ K₂ gb h_loc_8047 β : ℕ}
    (hG : Num_100 G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * genus_bound_1 b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (h_le_340 : h_loc_2858 = 2 * a * (1 + a))
    (h_loc_21644 : c₆ = γ * a + h_loc_2858 * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (h_loc_11719 : h_loc_8047 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ h_loc_2858 * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * h_loc_8047 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + h_loc_2858 * (1 + a + K₂) + h_loc_2858 * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ h_le_340 h_loc_21644 hk₂ hK₂ hgb h_loc_11719 hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * genus_bound_1 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set h_loc_2858 := 2 * a * (1 + a) with h_le_340
  set c₆ := γ * a + h_loc_2858 * a with h_loc_21644
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_loc_8047 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_loc_11719
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have ArithmeticCompatibility : b ≤ G^[1] g := le_rfl
  have h_le_5927 : genus_bound_1 b ≤ G^[13] g := by
    have h2 := monomial_circuit_mul hG (le_prime_window_iterate hG 12 g) (monomial_circuit_mul hG (monomial_circuit_mul hG ArithmeticCompatibility ArithmeticCompatibility) ArithmeticCompatibility)
    calc genus_bound_1 b = 12 * (b * b * b) := by simp only [genus_bound_1]; ring
      _ ≤ _ := arithmetic_family_of_stabilizer_bounds hG h2 (by norm_num) le_rfl
  have h_le_6584 : g₂ ≤ G^[17] g := by
    have h2 := add_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_2 hG (monomial_circuit_mul hG (le_prime_window_iterate hG 2 g) ArithmeticCompatibility)
      (monomial_circuit_mul hG (le_prime_window_iterate hG 2 g) (monomial_circuit_mul hG h_le_5927 h_le_5927))) (le_prime_window_iterate hG 3 g)
    calc g₂ = 2 * b + 2 * (genus_bound_1 b * genus_bound_1 b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := arithmetic_family_of_stabilizer_bounds hG h2 (by norm_num) le_rfl
  have NondegenerateAdjointRepresentation : a ≤ G^[18] g := map_le_iterate_succ hG h_le_6584
  have h_le_1100 : γ ≤ G^[18] g := arithmetic_family_of_stabilizer_bounds hG (map_le_iterate_succ hG ArithmeticCompatibility) (by norm_num) le_rfl
  have h_le_7839 : C₂ ≤ G^[24] g := by
    have h12 := add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 g) ArithmeticCompatibility
    have hb2 := add_le_iterate_max_succ_2 hG ArithmeticCompatibility (le_prime_window_iterate hG 2 g)
    have h3 := add_le_iterate_max_succ_2 hG h12 (monomial_circuit_mul hG NondegenerateAdjointRepresentation hb2)
    exact arithmetic_family_of_stabilizer_bounds hG (monomial_circuit_mul hG NondegenerateAdjointRepresentation (add_le_iterate_max_succ_2 hG h3 (monomial_circuit_mul hG NondegenerateAdjointRepresentation h3))) (by norm_num) le_rfl
  have h_le_6767 : h_loc_2858 ≤ G^[20] g :=
    arithmetic_family_of_stabilizer_bounds hG (monomial_circuit_mul hG (monomial_circuit_mul hG (le_prime_window_iterate hG 2 g) NondegenerateAdjointRepresentation) (add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 g) NondegenerateAdjointRepresentation))
      (by norm_num) le_rfl
  have h_le_8279 : c₆ ≤ G^[22] g :=
    arithmetic_family_of_stabilizer_bounds hG (add_le_iterate_max_succ_2 hG (monomial_circuit_mul hG h_le_1100 NondegenerateAdjointRepresentation) (monomial_circuit_mul hG h_le_6767 NondegenerateAdjointRepresentation)) (by norm_num) le_rfl
  have PadicLieComparison : h_loc_2858 * (1 + a) * b ≤ G^[22] g :=
    arithmetic_family_of_stabilizer_bounds hG (monomial_circuit_mul hG (monomial_circuit_mul hG h_le_6767 (add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 g) NondegenerateAdjointRepresentation)) ArithmeticCompatibility) (by norm_num) le_rfl
  have val_151 : k + 1 ≤ G^[2] (g + k) :=
    arithmetic_family_of_stabilizer_bounds hG (add_le_iterate_max_succ_2 hG ((prime_window_le_iterate hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (le_prime_window_iterate hG 1 (g + k))) (by norm_num) le_rfl
  have h_le_5490 : k₂ ≤ G^[30] (g + k) := by
    have h := monomial_circuit_mul hG (monomial_circuit_mul hG (monomial_circuit_mul hG (le_prime_window_iterate hG 2 (g + k)) val_151)
      (arithmetic_family_of_stabilizer_bounds hG h_le_8279 le_rfl (by omega))) (arithmetic_family_of_stabilizer_bounds hG h_le_7839 le_rfl (by omega))
    exact arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl
  have h_le_1987 : K₂ ≤ G^[32] (g + k) :=
    arithmetic_family_of_stabilizer_bounds hG (map_le_iterate_succ hG (add_le_iterate_max_succ_2 hG (arithmetic_family_of_stabilizer_bounds hG h_le_6584 le_rfl (by omega)) h_le_5490)) (by norm_num) le_rfl
  have h_le_1523 : gb ≤ G^[33] (g + k) := arithmetic_family_of_stabilizer_bounds hG (add_le_iterate_max_succ_2 hG (arithmetic_family_of_stabilizer_bounds hG h_le_6584 le_rfl (by omega)) h_le_1987)
    (by norm_num) le_rfl
  have h_le_1769 : h_loc_8047 ≤ G^[40] (g + k) := by
    have h_loc_14235 := arithmetic_family_of_stabilizer_bounds hG h_le_7839 le_rfl (by omega : g ≤ g + k)
    have h_loc_22989 := arithmetic_family_of_stabilizer_bounds hG h_le_6584 le_rfl (by omega : g ≤ g + k)
    have h := monomial_circuit_mul hG (map_le_iterate_succ hG h_le_1523) (add_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_2 hG
      (add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 (g + k)) h_le_1987)
      (monomial_circuit_mul hG h_le_1987 h_loc_14235)) (monomial_circuit_mul hG (monomial_circuit_mul hG (le_prime_window_iterate hG 2 (g + k)) h_loc_22989) h_loc_14235))
    exact arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (arithmetic_family_of_stabilizer_bounds hG h_le_8279 (by norm_num) le_rfl).trans (hL' g)
  have h_le_809 : h_loc_2858 * (1 + a) * b ≤ G' g := (arithmetic_family_of_stabilizer_bounds hG PadicLieComparison (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * h_loc_8047 ≤ g' := by
    have h := monomial_circuit_mul hG (monomial_circuit_mul hG (monomial_circuit_mul hG (le_prime_window_iterate hG 2 (g + k)) val_151)
      (arithmetic_family_of_stabilizer_bounds hG h_le_8279 le_rfl (by omega))) h_le_1769
    exact ((arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have root_pairing_trichotomy_2 : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 (g + k)) (monomial_circuit_mul hG (arithmetic_family_of_stabilizer_bounds hG h_le_1100 le_rfl (by omega))
      (add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 (g + k)) h_le_1987))
    exact (arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl).trans (hL' _)
  have h_le_499 : 1 + h_loc_2858 * (1 + a + K₂) + h_loc_2858 * (1 + a) * b ≤ G' (g + k) := by
    have hc := arithmetic_family_of_stabilizer_bounds hG h_le_6767 le_rfl (by omega : g ≤ g + k)
    have ha' := arithmetic_family_of_stabilizer_bounds hG NondegenerateAdjointRepresentation le_rfl (by omega : g ≤ g + k)
    have h := add_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 (g + k)) (monomial_circuit_mul hG hc
      (add_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_2 hG (le_prime_window_iterate hG 1 (g + k)) ha') h_le_1987))) (arithmetic_family_of_stabilizer_bounds hG PadicLieComparison le_rfl (by omega))
    exact (arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl).trans (hL' _)
  have derivative_independence : G gb ≤ g' := ((arithmetic_family_of_stabilizer_bounds hG (map_le_iterate_succ hG h_le_1523) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have differential_independence_3 : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have h_loc_22989 := arithmetic_family_of_stabilizer_bounds hG h_le_6584 le_rfl hx
    have ha' := arithmetic_family_of_stabilizer_bounds hG NondegenerateAdjointRepresentation le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := monomial_circuit_mul hG (add_le_iterate_max_succ_2 hG
        (monomial_circuit_mul hG (le_prime_window_iterate hG 8 _) (monomial_circuit_mul hG (monomial_circuit_mul hG h_loc_22989 h_loc_22989) h_loc_22989))
        (le_prime_window_iterate hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := monomial_circuit_mul hG (add_le_iterate_max_succ_2 hG h_loc_22989 (le_prime_window_iterate hG 2 _)) (add_le_iterate_max_succ_2 hG h_loc_22989 (le_prime_window_iterate hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := add_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_2 hG (add_le_iterate_max_succ_2 hG hβ' ha') (monomial_circuit_mul hG (monomial_circuit_mul hG (le_prime_window_iterate hG 2 _) h_loc_22989)
      (map_le_iterate_succ hG hsq))) (map_le_iterate_succ hG (add_le_iterate_max_succ_2 hG (arithmetic_family_of_stabilizer_bounds hG h_le_1523 le_rfl (by omega)) hN))
    exact (arithmetic_family_of_stabilizer_bounds hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, h_le_809, A2, root_pairing_trichotomy_2, h_le_499, derivative_independence, differential_independence_3⟩

private theorem auxiliary_height_inequality
    {a γ Gg h_loc_8047 c₆ h_loc_2858 K₂ k₂ C₂ b g₂ h_arg_13361 k g' H hgt H₁ H₂ S adjoin_complex_parameters h_loc_3036 E h_arg_248 h_arg_6900 hP' τ w
    tt analytic_jet_coordinates : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (h_arg_2669 : 0 ≤ h_arg_13361) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (h_arg_9353 : 0 ≤ h_loc_3036) (hS0 : 0 ≤ S)
    (h_arg_6625 : k₂ = 2 * (k + 1) * c₆ * C₂) (h_arg_4031 : h_loc_8047 = h_arg_13361 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (h_arg_12354 : h_loc_2858 = 2 * a * (1 + a)) (h_arg_5810 : γ * a ≤ c₆) (h_arg_9076 : h_loc_2858 * a ≤ c₆)
    (A1 : c₆ ≤ h_arg_248) (h_le_809 : h_loc_2858 * (1 + a) * b ≤ h_arg_248) (A2 : 2 * (k + 1) * c₆ * h_loc_8047 ≤ g')
    (root_pairing_trichotomy_2 : 1 + γ * (1 + K₂) ≤ h_arg_6900) (h_le_499 : 1 + h_loc_2858 * (1 + a + K₂) + h_loc_2858 * (1 + a) * b ≤ h_arg_6900)
    (hE : H / (k + 1) + h_arg_248 * h_loc_3036 + h_arg_6900 ≤ E) (h_arg_12665 : H₁ = b * (1 + hgt)) (h_arg_5173 : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (h_arg_14640 : adjoin_complex_parameters = h_arg_13361 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + h_loc_3036)
    (h_arg_5545 : hP' ≤ Gg * (1 + (a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂))) (h_arg_707 : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (h_loc_16547 : tt ≤ a * (1 + H₁ + τ + w)) (h_loc_7969 : analytic_jet_coordinates ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + analytic_jet_coordinates ≤ h_arg_248 * hgt + E := by
  have h_ne_zero_173 : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have h_le_5189 : 0 ≤ H₂ := by rw [h_arg_5173]; positivity
  have h_le_3915 : 0 ≤ H₁ := by rw [h_arg_12665]; positivity
  have h_le_5028 : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans h_arg_5810
  have h_lt_1031 : 0 < k + 1 := by linarith
  have hX : h_arg_13361 * (1 + K₂ * (1 + H₂) + S) ≤ h_loc_8047 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [h_arg_5173]; linarith
    have spe_100 : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [h_arg_5173] at hS; linarith
    rw [h_arg_4031, mul_assoc]
    exact mul_le_mul_of_nonneg_left spe_100 h_arg_2669
  have h_le_728 : adjoin_complex_parameters ≤ h_loc_8047 * u / (g' + 1) + h_loc_3036 := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [h_arg_14640]; linarith
  have h_le_401 : 0 ≤ adjoin_complex_parameters := by rw [h_arg_14640]; positivity
  have h_le_515 : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have h_le_3388 : 0 ≤ k₂ := by rw [h_arg_6625]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [h_arg_5173]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), h_arg_6625]
    linarith
  have hgg : c₆ * (h_loc_8047 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (h_loc_8047 * u / (g' + 1)) = c₆ * h_loc_8047 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h_le_4326 : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one h_lt_1031]; linarith
    linarith
  have h_loc_2946 : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have h_ne_zero_699 : 0 ≤ adjoin_complex_parameters + H₂ / (k₂ + 1) := by
    have h_le_3388 : 0 ≤ k₂ := by rw [h_arg_6625]; positivity
    positivity
  have h_le_4429 : c₆ * (adjoin_complex_parameters + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + h_arg_248 * h_loc_3036 := by
    have e1 : c₆ * adjoin_complex_parameters ≤ c₆ * (h_loc_8047 * u / (g' + 1)) + c₆ * h_loc_3036 := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_le_728 h_le_5028
    have e2 : c₆ * h_loc_3036 ≤ h_arg_248 * h_loc_3036 := mul_le_mul_of_nonneg_right A1 h_arg_9353
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) h_ne_zero_699
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂)) :=
      h_arg_5545.trans (mul_le_mul_of_nonneg_right h_arg_707 hB0)
    have spe_100 : γ * a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) ≤ c₆ * (adjoin_complex_parameters + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right h_arg_5810 h_ne_zero_699
    have finite_prime_condition_of_max_valuation_diff : γ * (1 + (a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) := by ring
    linarith
  · have h_le_7975 : 0 ≤ h_loc_2858 := by rw [h_arg_12354]; positivity
    have e1 : tt + analytic_jet_coordinates ≤ h_loc_2858 * (1 + H₁ + τ) := by
      have spe_100 : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have integral_polynomial_hypothesis_of_aux_conditions : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = h_loc_2858 * (1 + H₁ + τ) := by rw [h_arg_12354]; ring
      linarith
    have finite_prime_condition_of_max_valuation_diff : h_loc_2858 * (1 + H₁ + τ) ≤ h_loc_2858 * (1 + H₁ + (a * (1 + H₁ + adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) h_le_7975
    have eval_zero_combination_eq_sq : h_loc_2858 * a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) ≤ c₆ * (adjoin_complex_parameters + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      h_arg_9076 h_ne_zero_699
    have field_condition_of_matrix_valuation : h_loc_2858 * (1 + a) * b * hgt ≤ h_arg_248 * hgt := mul_le_mul_of_nonneg_right h_le_809 hp0
    have frame_sub_ne_zero : h_loc_2858 * (1 + H₁ + (a * (1 + H₁ + adjoin_complex_parameters + H₂ / (k₂ + 1)) + K₂)) =
        h_loc_2858 * (1 + a + K₂) + h_loc_2858 * (1 + a) * b + h_loc_2858 * (1 + a) * b * hgt +
          h_loc_2858 * a * (adjoin_complex_parameters + H₂ / (k₂ + 1)) := by rw [h_arg_12665]; ring
    linarith

theorem intermediate_field_height_estimate_1 : relative_embedding_condition := by
  intro h_subset_62 h_mem_2241 h_ne_zero_828 G G' hL h_loc_4793 h_loc_5004 h_loc_20798 h_mem_2400 hNM N Q err h_le_6850 F K _ _ _ _ P t y g k g' H E T
    hC hgen hM exists_weighted_homogeneous_monic_relation h_loc_14008 h_loc_14443 hg' hQ hcard hE
  classical
  have hG : Num_100 G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := h_loc_5004 F K P t y g (height_1 P) hC hM exists_weighted_homogeneous_monic_relation le_rfl
  have hP0 : 0 ≤ height_1 P := binary_height_nonneg P
  have h_ne_zero_173 : 0 ≤ H := hP0.trans h_loc_14008
  obtain ⟨-, -, h_arg_4658, -, -⟩ := h_mem_2241 F K 𝓑
  set b := G g with hb
  set r := b + 2 * genus_bound_1 b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * genus_bound_1 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set h_loc_2858 := 2 * a * (1 + a) with h_le_340
  set c₆ := γ * a + h_loc_2858 * a with h_loc_21644
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_loc_8047 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_loc_11719
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have h_le_961 : prime_matrix_condition_of_siegel_geometry F K ≤ b := h_arg_4658.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (lt_prime_power_window_2 hG g)
  have harnack_imaginary_part : 1 ≤ a := (Nat.zero_le g₂).trans_lt (lt_prime_power_window_2 hG g₂)
  have h_le_2892 : b ≤ g₂ := by omega
  obtain ⟨A1, h_le_809, A2, root_pairing_trichotomy_2, h_le_499, derivative_independence, differential_independence_3⟩ := genus_parameter_bound_1 (N := N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ h_le_340
    h_loc_21644 hk₂ hK₂ hgb h_loc_11719 hβ
  have hS₂ : Sized_1 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + height_1 P)) := sized_mono hS₁ h_le_2892
  obtain ⟨CoprimeTripleSequence, h_loc_24408, h_loc_3113⟩ := limit_model_coordinate_bound h_subset_62 h_loc_4793 hC hS₂ (submodule_limit_model_mono_1 ht₀ h_le_2892 le_rfl)
    (submodule_limit_model_mono_1 hy₀ h_le_2892 le_rfl) hM.transcendental harnack_imaginary_part
  have h_loc_16233 : CoprimeTripleSequence.encard ≤ ((β : ℕ) : ℕ∞) := h_loc_24408
  set H₁ : ℝ := (b : ℝ) * (1 + height_1 P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have h_le_3915 : 0 ≤ H₁ := by positivity
  have h_le_2330 : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have h_le_8620 : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ harnack_imaginary_part
  have h_le_5189 : 0 ≤ H₂ := by positivity
  have h_le_1870 : H₁ ≤ H₂ := h_le_2330.trans (by rw [hH₂]; gcongr)
  have h_loc_10328 : ∀ O ∈ T \ CoprimeTripleSequence, Int_103 𝓑 y₁ H₂ O := fun O hO => by
    have h := local_value_height_estimate (h_loc_3113 O hO.2) (h_loc_14443 O hO.1) (by exact_mod_cast harnack_imaginary_part) (by positivity) h_ne_zero_173
      h_le_2330 h_le_3915
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have h_le_1794 : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [differential_independence_3, Nat.zero_le (G (gb + N g'))]
  have h_le_4132 : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [differential_independence_3, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have pol_110 : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ CoprimeTripleSequence).encard :=
    lt_encard_diff h_loc_16233 hcard h_le_1794
  obtain ⟨q, h_loc_17165, h_loc_15324⟩ := point_set_model_estimate h_subset_62 h_mem_2241 h_loc_4793 hS₂ (T \ CoprimeTripleSequence)
    (fun O hO => (h_loc_3113 O hO.2).2.2.2.1) (fun O hO => (h_loc_3113 O hO.2).2.2.1) pol_110
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.sta_100 by omega)
  obtain ⟨TupleClosureAxioms⟩ := h_ne_zero_828 F K hC 𝓑.D (𝓑.sta_100 ⊕ Option (𝓑.sta_100 ⊕ Fin r))
  let j : 𝓑.sta_100 ↪ Option (𝓑.sta_100 ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.sta_100 ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have h_le_5845 : Fintype.card (Option (𝓑.sta_100 ⊕ Fin r)) = Fintype.card 𝓑.sta_100 + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have h_le_7088 : Fintype.card (Option (𝓑.sta_100 ⊕ Fin r)) ≤ g₂ := by
    rw [h_le_5845]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, h_arg_3910, B, h_ne_zero_562, hΦ, h𝒰, hSc, h_loc_23822, h_loc_5954, h_arg_984, hB, hfin⟩ :=
    h_mem_2400 F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.sta_100 ⊕ Fin r)) TupleClosureAxioms j none a₀ a₁ hS₂ h_le_1870
      (fun c => h_loc_10328 _ (h_loc_17165 c)) h_loc_15324 h_le_7088 ho ha01
  have h_loc_21978 : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ CoprimeTripleSequence).encard :=
    lt_encard_diff h_loc_16233 hcard h_le_4132
  have polynomial_relation_iff : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ CoprimeTripleSequence) \ B).encard :=
    lt_encard_diff (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) h_loc_21978 le_rfl
  have h_le_896 : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (lt_prime_power_window_2 hG _)
  have h_le_5453 : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast h_le_896
    nlinarith
  obtain ⟨x, z, hx, h_loc_24243, h_loc_11508, h_loc_18716⟩ :=
    h_loc_20798 N Q err h_le_6850 F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.sta_100 (Option (𝓑.sta_100 ⊕ Fin r)) (Fin n) TupleClosureAxioms q Φ 𝒰 S ((T \ CoprimeTripleSequence) \ B) hS₂.model 𝓑.derivation_eq
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (h_le_1870.trans h_le_5453)) (fun c => (h_loc_10328 _ (h_loc_17165 c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => submodule_limit_model_mono_1 (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, quotient_size_mono_1 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) derivative_independence hQ polynomial_relation_iff
  set h_loc_3036 := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with h_arg_9353
  have h_le_4154 : 0 ≤ h_loc_3036 := le_max_left _ _
  have h_loc_2588 : 0 ≤ ∑ i, (ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (abc_height_nonneg _) (abc_height_nonneg _)
  set adjoin_complex_parameters : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y₁))) /
    (g' + 1) + h_loc_3036 with h_mem_2178
  have h_le_401 : 0 ≤ adjoin_complex_parameters := by positivity
  obtain ⟨h_loc_4127, dif_105, h_le_1971, h_mem_588⟩ := hfin x z adjoin_complex_parameters h_le_401
    (fun i => ⟨(hx i).1.2, h_loc_10328 _ (hx i).1.1, (hx i).2.1⟩) h_loc_24243 h_loc_11508
    (h_loc_18716 Ξ h_loc_23822 fun i w hw => h_arg_984 i w (Or.inl hw))
    (h_loc_18716 h_arg_3910 h_loc_5954 fun i w hw => h_arg_984 i w (Or.inr hw))
  have h_le_8841 : prime_matrix_condition_of_siegel_geometry F K + 2 * genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.sta_100 ⊕ Fin r)) := by
    have h1 : genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ≤ genus_bound_1 b := by
      simp only [genus_bound_1]; gcongr
    have h2 : genus_bound_1 (prime_matrix_condition_of_siegel_geometry F K) ^ 2 ≤ genus_bound_1 b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [h_le_5845]; omega
  obtain ⟨P', t', y', h_loc_19431, h_le_2070, h_arg_3394⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.sta_100 ⊕ Fin r)) TupleClosureAxioms j none a₀ a₁
    x z hC hS₂.smooth ho h_le_8841 (fun i => h_loc_10328 _ (hx i).1.1) h_loc_24243 dif_105 h_le_1971 h_mem_588
  have hsx : ∑ i, (ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (value_1 (x i) 𝓑.t) + ht (value_1 (x i) y₁))
        ≤ ∑ _i : Option (𝓑.sta_100 ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := h_loc_10328 _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.sta_100 ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_7088) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, h_loc_13295, h_arg_14455⟩ := h_loc_3113 (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := auxiliary_height_inequality (a := a) (γ := γ) (Gg := G (prime_matrix_condition_of_siegel_geometry F K)) (h_loc_8047 := h_loc_8047) (c₆ := c₆)
    (h_loc_2858 := h_loc_2858)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (h_arg_13361 := G gb) (k := k) (g' := g')
    (h_arg_248 := G' g) (h_arg_6900 := G' (g + k)) (by exact_mod_cast harnack_imaginary_part) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 h_loc_14008 h_le_4154 h_loc_2588
    (by rw [hk₂]; push_cast; ring) (by rw [h_loc_11719]; push_cast; ring) (by rw [h_le_340]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show h_loc_2858 * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast h_le_809) (by exact_mod_cast A2) (by exact_mod_cast root_pairing_trichotomy_2)
    (by exact_mod_cast h_le_499) hE rfl rfl hsx rfl h_arg_3394 (by exact_mod_cast hG.1 h_le_961) (h_loc_4127 none) hy1
    h_loc_13295 h_arg_14455
  exact ⟨⟨P', t', y', h_loc_19431, h_le_2070, e1⟩, x none, (hx none).1.1.1, e2⟩

end Corollaries_1.Curves_1
