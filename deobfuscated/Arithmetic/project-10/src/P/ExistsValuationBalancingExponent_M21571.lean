module
public import P.CompareCompatibleMatrixImages_M43053
public import P.FgAdjoinAndIsTranscendenceBasis_M11848

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.translated_modular_norm

namespace MvPolynomialCoefficients

theorem log_divisor_sum_le_of_dvd {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : derivation_finset_prod x ≤ derivation_finset_prod a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem log_height_div_le_of_int_bounds {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : derivation_finset_prod a ≤ B) (h₂ : derivation_finset_prod b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (arithmetic_product_nonneg b).trans h₂
  have key : ∀ x : ℤ, derivation_finset_prod x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (arithmetic_product_nonneg b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((log_divisor_sum_le_of_dvd ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((log_divisor_sum_le_of_dvd hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem integer_power_height_le (x : ℤ) (a : ℕ) : derivation_finset_prod (x ^ a) ≤ a * derivation_finset_prod x := by
  induction a with
  | zero => simp [derivation_finset_prod]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [integer_height_mul_le (x ^ a) x]

theorem arithmetic_product_eq_log {x : ℤ} (h : 0 < x) : derivation_finset_prod x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [derivation_finset_prod, abs_of_pos (by linarith), max_eq_right this]

theorem cast_eval_eq_eval_map {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem exists_valuation_balancing_exponent {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : SymplecticLieConditions f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem symplectic_lie_conditions_compare (T : Finset φ) : SymplecticLieConditions (compare_compatible_matrix_images σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((symplectic_lie_conditions_variable _).mul (symplectic_lie_conditions_prod _ fun f _ => symplectic_lie_conditions_variable _)).mul (symplectic_lie_conditions_prod _ fun f _ => symplectic_lie_conditions_variable _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem negligible_height_of_degree_bound (hS : witt_weight_filtration_membership) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (blo_104 : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : has_negligible_height k (3 * Q) J (hom k D))
    (hb : ∀ f w, has_negligible_height k (3 * Q) J (hom k (b f w))) :
    has_negligible_height k' Q J (auxiliary_relation_polynomial_2 k D bi) ∧ ∀ l, has_negligible_height k' Q J (relation_polynomial_2 k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (IndependentTriple σ ν φ) ℤ} {e e' : ℕ},
      has_negligible_height k (3 * Q) J F → SymplecticLieConditions g e → SymplecticLieConditions g' e' → k + e ≤ k' → k + e' ≤ k' →
      has_negligible_height k' Q J (rename .inl F * g) ∧ has_negligible_height k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he lie_bracket_eq_zero_of_ne
    obtain ⟨x, rfl, hx⟩ := exists_valuation_balancing_exponent hg
    obtain ⟨y, rfl, hy⟩ := exists_valuation_balancing_exponent hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective blo_104 hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (IndependentTriple σ ν φ) ℤ} {e : ℕ},
      has_negligible_height k (3 * Q) J F → SymplecticLieConditions g e → k + e ≤ k' → has_negligible_height k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have h_loc_4615 : ∀ f, SymplecticLieConditions (o097893 bi σ f) 1 := fun f => symplectic_lie_conditions_variable _
  refine ⟨one hD ((h_loc_4615 none).mul (symplectic_lie_conditions_compare _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((symplectic_lie_conditions_variable _).mul (h_loc_4615 none)).mul (symplectic_lie_conditions_compare _)) (by omega)
  · rw [relation_polynomial_2]
    split_ifs
    · exact one hD ((symplectic_lie_conditions_compare _).mul (((symplectic_lie_conditions_variable _).mul (h_loc_4615 _)).mul ((symplectic_lie_conditions_variable _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((symplectic_lie_conditions_compare _).mul (h_loc_4615 none)) ((symplectic_lie_conditions_compare _).mul ((h_loc_4615 none).mul
        (((symplectic_lie_conditions_variable _).mul (symplectic_lie_conditions_variable _)).mul ((symplectic_lie_conditions_variable _).pow a)))) (by omega) (by omega)).2

theorem witt_polynomial_substitution_bound {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : AnalyticCoordinateData K n (α ⊕ β)} (h : FilteredLocalRepresentation p K n den num e u k P) (hk : k ≤ k') :
    FilteredLocalRepresentation p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : AnalyticCoordinateData K n ι}, A ∈ weight_filtration_1 p _ K 1 k → A ∈ weight_filtration_1 p _ K 1 k' := fun hA =>
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, abv_100⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, abv_100⟩

theorem period_growth_inequalities (n k k' h_le_1771 h_le_3116 h_arg_2747 period_growth_bounds : ℕ) :
    (h_le_1771 + h_le_3116) * k + (n * k + 1) * (h_arg_2747 * ((h_le_1771 + h_le_3116) * k * k + 2)) + 1 ≤ period_growth_bound_1 n k k' h_le_1771 h_le_3116 h_arg_2747 period_growth_bounds ∧
    k' + 2 * k + 2 * period_growth_bounds + n * k + 5 ≤ period_growth_bound_1 n k k' h_le_1771 h_le_3116 h_arg_2747 period_growth_bounds := by
  rw [period_growth_bound_1]
  generalize h_le_1771 + h_le_3116 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (h_arg_2747 * (c * k * k + 2)) ≤ (a + 2) * ((h_arg_2747 + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((h_arg_2747 + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos h_arg_2747)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (h_arg_2747 + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((h_arg_2747 + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end MvPolynomialCoefficients
open MvPolynomialCoefficients

theorem finite_family_criterion_4 : arithmetic_parameters_of_finite_height := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' h_le_1158 κ m h_arg_8124 h_loc_19311 _ hk hI hM h_le_3868 J t D b bi cls M blo_104 ht h_loc_14320 exists_subst_hom_preserving_constant hD pri_105
    hint hinf h_loc_4271 M0 signed_level_action_growth_bounds hpr
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := period_growth_inequalities n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans h_le_3868)
  replace power_growth_estimate_of_le_pow := power_growth_estimate_of_le_pow.trans h_le_3868
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 blo_104
  have derivation_coordinate_eq_sum : k * (Fintype.card (σ ⊕ ν) + 1) ≤ h_le_1158 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have eval_le_of_perm_products : ∀ x : ℕ, x ≤ h_arg_8124 + h_le_1158 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * h_loc_19311 + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans blo_104
  have complex_sequence_estimate : 1 ≤ J := by exact_mod_cast eval_le_of_perm_products 1 (by omega)
  have mutual_dependence_and_separation_1 := eval_le_of_perm_products _ (show 3 * h_loc_19311 ≤ _ by omega)
  have continuous_derivative_bound_3 := eval_le_of_perm_products _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have complex_block_matrix : 0 < J := by linarith
  have com_109 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * h_loc_19311 + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at h_loc_14320 exists_subst_hom_preserving_constant hinf
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have negligible_height_of_weight_bound : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, has_negligible_height k Q J F → Q' ≤ Q → has_negligible_height k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [derivation_finset_prod] using complex_block_matrix.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (arithmetic_product_nonneg _)).trans (hF.2 c)
  obtain ⟨N, x, is_compatible_lie_extension, hx, height_one_prime_weight, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, h_arg_1129, h_arg_12782⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at height_one_prime_weight lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 mutual_dependence_and_separation_1 continuous_derivative_bound_3
  rw [hcd] at n1 continuous_derivative_bound_3
  have h_loc_457 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have h_le_1554 : ∀ o, derivation_finset_prod (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [h_arg_1129 ▸ height_one_prime_weight, h_arg_12782 l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, has_negligible_height k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ derivation_finset_prod (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [cast_eval_eq_eval_map, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [h_arg_1129, h_arg_12782, hx], h_arg_1129]
    · have h1 := negligible_height_of_weight_bound (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 complex_block_matrix.le (by positivity) (fun a => by simpa using h1.2 a) h_le_1554
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have padic_field_derivation : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val h_loc_14320).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ h_loc_457) hD this.symm
  have exists_valuation_extension_adjoin : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val h_loc_14320).1, (val (exists_subst_hom_preserving_constant f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ h_loc_457)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [exists_valuation_extension_adjoin]; exact log_height_div_le_of_int_bounds padic_field_derivation (val (exists_subst_hom_preserving_constant f w)).2 (val h_loc_14320).2) (by positivity)
  have int_109 : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 padic_field_derivation
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, exists_valuation_extension_adjoin]
    field_simp
  have filtration_height_data : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero h_loc_457 (pri_105 f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, eventually_distance_bound_of_rationality, local_exponent_sum_sub_correction⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (filtration_height_data none)
    (fun f => ⟨mul_ne_zero (filtration_height_data _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have exi_138 := mul_le_mul_of_nonneg_right n1 complex_block_matrix.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have projection_eq_of_bracket_eq_zero : 0 ≤ n * k * (s * J) := by positivity
  have normalized_inverse_data_pow : ∀ f, derivation_finset_prod (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (integer_power_height_le _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, derivation_finset_prod (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ h_le_1158 * J := fun f => by
    linarith [integer_height_mul_le (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), normalized_inverse_data_pow none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = derivation_finset_prod (d none) / J + 1 / Q := ⟨_, rfl⟩
  have symplectic_pairing_from_rows : t₀ * J = derivation_finset_prod (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := arithmetic_product_nonneg (d none); rw [ht₀]; positivity
  have h_le_6736 : J / Q ≤ J := div_le_self complex_block_matrix.le has_maximal_galois_displacement
  have h_le_7406 : 0 ≤ J / Q := by positivity
  have integer_matrix_certificate_spec : t₀ ≤ h_le_1158 := le_of_mul_le_mul_right (by linarith [ld none]) complex_block_matrix
  have h_le_5957 : ∀ w, derivation_finset_prod (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : derivation_finset_prod (y none w) ≤ derivation_finset_prod (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [derivation_finset_prod, derivation_finset_prod, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, derivation_finset_prod v ≤ h_le_1158 * J → derivation_finset_prod v ≤ h_le_1158 * J ∧ (0 : ℝ) ≤ h_le_1158 ∧ (h_le_1158 : ℝ) ≤ h_le_1158 :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ : ∃ z : IndependentTriple σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun map_zeta_ratio_inv_action
  have em : ∀ T, eval z (compare_compatible_matrix_images σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [compare_compatible_matrix_images, map_mul, map_prod, eval_X, z0, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, h_arg_1129]
  have en : ∀ f, eval z (o097893 bi σ f) = x (.inr (bi f)) := fun f => by rw [o097893, eval_X, z0, h_arg_12782]
  have lie_derivation_defects : eval z (auxiliary_relation_polynomial_2 k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [auxiliary_relation_polynomial_2, map_mul, map_mul, eval_rename, map_zeta_ratio_inv_action, en, em]
  obtain ⟨h_arg_6865, h_arg_4408⟩ := negligible_height_of_degree_bound hS (a := n * k) (k' := h_le_1158) bi mutual_dependence_and_separation_1 (by omega) (negligible_height_of_weight_bound h_loc_14320 (by omega))
    fun f w => negligible_height_of_weight_bound (exists_subst_hom_preserving_constant f w) (by omega)
  obtain ⟨H, H0, bounded_field_representation, finite_place_sum, lattice_hermite_polynomial⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (auxiliary_relation_polynomial_2 k D bi) (relation_polynomial_2 k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => h_le_1158) (Sum.elim (fun f => f.elim t₀ fun _ => h_le_1158) fun _ => h_le_1158))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => h_le_1158) fun _ => h_le_1158)) (t₀ * (n * k : ℕ)) M (eval_le_of_perm_products _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [h_le_1554 o])
      · exact ⟨show derivation_finset_prod (z (.inr (.inl none))) ≤ t₀ * J by rw [determinant_product_equations_of_fintype]; linarith, t0, integer_matrix_certificate_spec⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [determinant_product_equations_of_fintype]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact unit_equation_ratio_height_le f ▸ h1.trans (la f)
        · rw [four_tuple_coordinates]
          linarith [lx (.inr (bi none))]
        · exact h_loc_6351 f ▸ h3.trans (la f)
      · exact ⟨h_le_5957 w, t0, integer_matrix_certificate_spec⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), normalized_inverse_data_pow (some f)]))
    h_arg_6865 h_arg_4408
    (by
      rw [Sum.elim_comp_inl, lie_derivation_defects]
      exact mul_ne_zero padic_field_derivation (mul_ne_zero (filtration_height_data _) (mul_ne_zero (mul_ne_zero is_compatible_lie_extension.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, lie_derivation_defects]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [relation_polynomial_2, map_mul, map_mul, map_mul, eval_rename, map_zeta_ratio_inv_action, en, em, eval_X, determinant_product_equations_of_fintype]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * int_109 f w
      · rw [relation_polynomial_2, map_mul, map_mul, eval_rename, map_zeta_ratio_inv_action, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, four_tuple_coordinates, determinant_product_equations_of_fintype]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, h_loc_6351,
            four_tuple_coordinates, determinant_product_equations_of_fintype]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from unit_equation_ratio_height_le f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from unit_equation_ratio_height_le f ▸ unit_equation_ratio_height_le f' ▸ eventually_distance_bound_of_rationality h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have bounded_complexity_of_uniform_implication : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => pri_105 _) (div_ne_zero (pow_ne_zero _ dq) (pri_105 _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := pri_105 none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * derivation_finset_prod (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos bounded_complexity_of_uniform_implication _).ne' (Rat.cast_ne_zero.2 (pri_105 _)), Real.log_pow, arithmetic_product_eq_log (d0 none), Nat.cast_mul]
      simp only [h2] at local_exponent_sum_sub_correction
      rw [h1, h3] at local_exponent_sum_sub_correction
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) h_loc_19311]
      have h5 : 1 / (h_le_1158 : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ h_le_1158 by omega))
      have abv_100 := mul_le_mul_of_nonneg_right (add_le_add h4 h5) complex_block_matrix.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have h_loc_9582 : (t₀ * (n * k : ℕ) + 1 / h_le_1158) * J = n * k * derivation_finset_prod (d none) + ((n : ℝ) * k / Q + 1 / h_le_1158) * J := by
        rw [add_mul, mul_right_comm, symplectic_pairing_from_rows]
        push_cast
        ring
      simp only [Sum.elim_inl, unit_equation_ratio_height_le]
      rw [← Finset.sum_div, le_div_iff₀ complex_block_matrix, h_loc_9582]
      linarith)
    M0 (signed_level_action_growth_bounds.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) complex_block_matrix.le))
    (fun p _ hp h_loc_18412 => by
      obtain ⟨Q₀, R, q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hpr p (by omega) h_loc_18412
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R h_loc_14320.1 (fun f w => (exists_subst_hom_preserving_constant f w).1) q0 bracket_quadratic_form_le definable_formula_exists_arrays
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, witt_polynomial_substitution_bound h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J complex_block_matrix.le H0 bounded_field_representation finite_place_sum ?_ (fun l => ?_) lattice_hermite_polynomial
  · show z (.inl none) ≠ 0
    rw [z0, h_arg_1129]
    exact is_compatible_lie_extension.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, h_arg_1129, h_arg_12782, hx]

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound
