import P.IntegralPolynomialHeightMulLe_M71633

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith MvPolynomial NumberFieldCoordinates EffectiveSubspace_1.NumberFieldCoordinates

section Field
variable {F : Type} [Field F] [NumberField F]

def infinite_place_index {d q : ℕ} (num : InfinitePlace F → Fin d) (h_loc_6440 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  h_loc_6440 (Function.invFun num ρ)

open Classical in
def enumerated_place_coefficient {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem place_reindex_apply {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (h_loc_6440 : InfinitePlace F → Fin q) (w : InfinitePlace F) : infinite_place_index num h_loc_6440 (num w) = h_loc_6440 w := by
  unfold infinite_place_index
  rw [Function.leftInverse_invFun hnum w]

theorem extend_place_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : enumerated_place_coefficient num c (num w) i =
        c w i := by
  unfold enumerated_place_coefficient
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem extend_place_outside_range {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : enumerated_place_coefficient num c ρ i = 0 := by
  unfold enumerated_place_coefficient
  rw [if_neg hρ]

theorem normalized_coordinate_bounds_1 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (nor_101 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ enumerated_place_coefficient num c ρ i ∧ enumerated_place_coefficient num c ρ i ≤ 1 := by
  unfold enumerated_place_coefficient
  split_ifs
  · exact ⟨nor_101 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def integral_matrix_parameters {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (h_loc_13883 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eva_110 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : auxiliary_variable_index_1 N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (h_loc_13883 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => eva_110 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ, (∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t,
      a, cc, gg, s₀, t₀] k

theorem eval_auxiliary_family_substitution {N q d : ℕ} (z : auxiliary_variable_index_1 N q d → 𝓞 F) (j : Fin N) :
    eval z (signed_maximal_minor_polynomial (𝓞 F) j) = eval_auxiliary_family (fun b i => z (auxiliary_variable_index_1.y b i)) j := by
  unfold signed_maximal_minor_polynomial eval_auxiliary_family
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem auxiliary_matrix_specialization {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (h_loc_13883 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (eva_110 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ lie_representation_prod N q t * ∑ j, B g i j * y b j =
        eva_110 (g, i) ^ lie_representation_prod N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, eva_110 (g', i) ^ fueter_polya_count N q t = (M : 𝓞 F) ^ pairing_count N q t)
    (h₁ : (M₀ : 𝓞 F) * eval_auxiliary_family y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (eval_auxiliary_family y j₂ + (sec_103 : 𝓞 F) * eval_auxiliary_family y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : polynomial_block_index_type N q d) :
    eval (integral_matrix_parameters (t := t) B h_loc_13883 y ε θ eva_110 y' A a cc gg s₀ t₀)
        (auxiliary_matrix_entry_polynomial N q d t (𝓞 F) B h_loc_13883 M M₀ sec_103 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, auxiliary_matrix_polynomial, integral_matrix_parameters]
  · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, integral_matrix_parameters]
  · fin_cases k
    · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, integral_matrix_parameters]
    · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, integral_matrix_parameters, auxiliary_variable_polynomial_1, Fintype.prod_prod_type]
  · simp only [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, auxiliary_matrix_polynomial, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, integral_matrix_parameters]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, auxiliary_variable_polynomial, auxiliary_variable_polynomial_1, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, integral_matrix_parameters]
      exact sub_eq_zero.2 hA
    · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, integral_matrix_parameters, eval_auxiliary_family_substitution, h₁]
    · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, integral_matrix_parameters, eval_auxiliary_family_substitution, h₂]
    · simp [auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, integral_matrix_parameters, hb]

end Field

theorem half_inverse_mul_defects_le_one (N q d t : ℕ) :
    0 ≤ 1 / (2 * (lie_derivation_defects N q d t : ℝ)) ∧ 1 / (2 * (lie_derivation_defects N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (lie_derivation_defects N q d t : ℝ)) * lie_derivation_defects N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (lie_derivation_defects N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ lie_derivation_defects N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem mul_kappa_eight_le_kappa_eleven {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8_1 N q ≤ kappa11_1 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8_1 N q ≤ 2 * d * N ^ 2 * kappa8_1 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11_1 N q d t := Nat.le_succ _

theorem scaled_kappa_nine_le_kappa_eleven (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9_1 N q t ≤ kappa11_1 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem twice_dim_le_kappa_eleven {N q d t : ℕ} : 2 * d * N ≤ kappa11_1 N q d t := by
  have hs : 1 ≤ kappa9_1 N q t + kappa8_1 N q := by unfold kappa8_1; omega
  have h1 : N ≤ N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9_1 N q t + kappa8_1 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := by ring
    _ ≤ kappa11_1 N q d t := Nat.le_succ _

theorem linear_le_initial_kappa {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ initial_kappa_bound N q d t := by
  have hA : 2 * d * N ≤ kappa11_1 N q d t := twice_dim_le_kappa_eleven
  unfold initial_kappa_bound
  nlinarith [Nat.zero_le (kappa11_1 N q d t * lie_derivation_defects N q d t),
    Nat.zero_le (pairing_count N q t * packing_scale N q t * (8 * d * N + 8))]

theorem dimension_sum_le_pairing_count {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6_1 N q + N * lie_representation_prod N q t ≤
    pairing_count N q t := by
  have hs : kappa6_1 N q + 4 ≤ kappa8_1 N q := by unfold kappa8_1; omega
  have hr : 0 < lie_representation_prod N q t := by unfold lie_representation_prod; positivity
  have hs1 : 0 < kappa8_1 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8_1 N q * lie_representation_prod N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6_1 N q ≤ N * N * (kappa8_1 N q * lie_representation_prod N q t) :=
    le_trans (by omega : kappa6_1 N q ≤ kappa8_1 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have spe_100 : N * lie_representation_prod N q t ≤ N * N * (kappa8_1 N q * lie_representation_prod N q t) :=
    calc N * lie_representation_prod N q t ≤ N * lie_representation_prod N q t * (N * kappa8_1 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8_1 N q * lie_representation_prod N q t) := by ring
  unfold pairing_count kappa9_1
  calc N * N + kappa6_1 N q + N * lie_representation_prod N q t ≤ 3 * (N * N * (kappa8_1 N q * lie_representation_prod N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8_1 N q * lie_representation_prod N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * kappa8_1 N q * (t + 1) * N * lie_representation_prod N q t := by ring

theorem coordinate_height_combination (pre_100 cN coordinate_field_const : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (h_le_3732 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ coordinate_field_const N q d t u * hh) :
    1 + (N : ℝ) * N + ((lie_derivation_defects N q d t + 1 : ℕ) : ℝ) * d +
        (((kappa6_1 N q : ℕ) : ℝ) * 1 + (N : ℝ) * lie_representation_prod N q t) + L +
      ((lie_representation_prod N q t + pairing_count N q t : ℕ) : ℝ) * x₀ + x₁ ≤ coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u * hh := by
  have hg := dimension_sum_le_pairing_count (q := q) (t := t) hN
  have log_height_nat_cast_le_finrank_mul : N * N + (lie_derivation_defects N q d t + 1) * d + kappa6_1 N q + N * lie_representation_prod N q t + 1 +
      (lie_representation_prod N q t + pairing_count N q t) * cN N q d t u + coordinate_field_const N q d t u ≤ coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u := by
    unfold coordinate_field_bound_1
    nlinarith [Nat.zero_le (lie_derivation_defects N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((pairing_count N q t + lie_representation_prod N q t + lie_derivation_defects N q d t * d + d) * coordinate_field_const N q d t u),
      Nat.zero_le ((pairing_count N q t + lie_representation_prod N q t + lie_derivation_defects N q d t * d + d + 4) * pre_100 N q d t u)]
  have h_loc_14127 : ((N * N + (lie_derivation_defects N q d t + 1) * d + kappa6_1 N q + N * lie_representation_prod N q t + 1 +
      (lie_representation_prod N q t + pairing_count N q t) * cN N q d t u + coordinate_field_const N q d t u : ℕ) : ℝ) ≤
               coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u := by
    exact_mod_cast log_height_nat_cast_le_finrank_mul
  push_cast at h_loc_14127 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((lie_derivation_defects N q d t : ℝ) + 1) * d + kappa6_1 N q + N * lie_representation_prod N q t := by
    positivity
  have shifted_commutator_sandwich_eq_zero := le_mul_of_one_le_right hC h_le_3732
  have mul_106 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (lie_representation_prod N q t : ℝ) + pairing_count N q t)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := mul_le_mul_of_nonneg_right h_loc_14127 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem factorial_le_exp_sq (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem coordinate_scale_estimate {N q d t : ℕ} (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {coordinate_scale_bound : ℝ} (h_loc_19003 : (N : ℝ) ≤ coordinate_scale_bound) (h_le_1577 : (kappa11_1 N q d t : ℝ) ≤ coordinate_scale_bound) (heR : (lie_derivation_defects N q d t : ℝ) ≤ coordinate_scale_bound)
    (h_loc_11357 : (initial_kappa_bound N q d t : ℝ) ≤ coordinate_scale_bound) (h_arg_12374 : 10 ≤ coordinate_scale_bound) (l : auxiliary_variable_index_1 N q d) :
    auxiliary_variable_weight_2 N q d t c' h' l ≤ 5 * coordinate_scale_bound ^ 2 := by
  have h_ne_zero_861 : (0 : ℝ) ≤ kappa11_1 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ lie_derivation_defects N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := half_inverse_mul_defects_le_one N q d t
  have h_loc_20091 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have tan_101 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h_loc_4851 : (kappa11_1 N q d t : ℝ) * lie_derivation_defects N q d t ≤ coordinate_scale_bound ^ 2 := by
    rw [sq]; exact mul_le_mul h_le_1577 heR he0 (by linarith)
  have h_le_3586 : coordinate_scale_bound ≤ coordinate_scale_bound ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11_1 N q d t : ℝ) + 1 / (2 * lie_derivation_defects N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11_1 N q d t : ℝ) + c' ρ i + 1 / (2 * lie_derivation_defects N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11_1 N q d t : ℝ) - (kappa9_1 N q t * ∑ i, c' ρ i + N * kappa8_1 N q) + 1 / (2 * lie_derivation_defects N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9_1 N q t := Nat.cast_nonneg _
    have h_loc_10252 : ((2 * d * N ^ 2 * kappa9_1 N q t : ℕ) : ℝ) ≤ kappa11_1 N q d t := by
      exact_mod_cast scaled_kappa_nine_le_kappa_eleven N q d t
    push_cast at h_loc_10252
    have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left hs hl
    have h_mem_1729 : (0 : ℝ) ≤ (N : ℝ) * kappa8_1 N q := by positivity
    nlinarith
  · show (initial_kappa_bound N q d t : ℝ) ≤ _
    nlinarith
  · show (initial_kappa_bound N q d t : ℝ) ≤ _
    nlinarith
  · show (initial_kappa_bound N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11_1 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11_1 N q d t : ℝ) + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t ≤ _
      nlinarith
    · show (initial_kappa_bound N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (initial_kappa_bound N q d t : ℝ) ≤ _
      nlinarith
    · show (initial_kappa_bound N q d t : ℝ) ≤ _
      nlinarith

theorem auxiliary_variable_weight_le {N q d t u : ℕ} (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : auxiliary_variable_index_1 N q d) : auxiliary_variable_weight_2 N q d t c' h' l ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, hlo_156⟩ := auxiliary_polynomial_bound_lower_bounds N q d t u
  have submodule_independence : 5 * auxiliary_polynomial_bound N q d t u ^ 2 ≤ 20 * auxiliary_polynomial_bound N q d t u ^ 4 := by
    have : auxiliary_polynomial_bound N q d t u ^ 2 ≤ auxiliary_polynomial_bound N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_loc_23798 : 5 * (auxiliary_polynomial_bound N q d t u : ℝ) ^ 2 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
    exact_mod_cast submodule_independence.trans (auxiliary_bound_fourth_pow_le N q d t u)
  exact (coordinate_scale_estimate hN exists_normalized_moment_derivative hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast hlo_156) l).trans h_loc_23798

theorem parameter_sum_le_quartic {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (hlo_156 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_mem_2364 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_loc_15306 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem auxiliary_dimension_sum_le (N q d t u : ℕ) :
    d * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 1 + 2 * kappa11_1 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      self_pairing_eq_one_of_not_isomorphic N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, hlo_156⟩ := auxiliary_polynomial_bound_lower_bounds N q d t u
  exact (parameter_sum_le_quartic hN hq hd hA he hlo_156).trans (auxiliary_bound_fourth_pow_le N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem auxiliary_factor_bound {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (blo_104 : 0 ≤ J) {ψ : 𝓞 F}
    {eva_110 : Fin q × Fin N → 𝓞 F}
    (hψ : translated_modular_norm.lie_hom_of_commutator ψ ≤ ((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) * J)
    (hu : ∀ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ (8 * d * N + 8) * J) :
    translated_modular_norm.lie_hom_of_commutator (ψ * ∏ g, eva_110 g ^ fueter_polya_count N q t) ≤ (initial_kappa_bound N q d t : ℝ) * J := by
  have hsum : ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g ^ fueter_polya_count N q t) ≤
      (packing_scale N q t : ℝ) * pairing_count N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, translated_modular_norm.lie_hom_of_commutator (eva_110 g ^ fueter_polya_count N q t)
        ≤ ∑ _g : Fin q × Fin N, (pairing_count N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (height_pow_le_mul _ _).trans
              (mul_le_mul (by exact_mod_cast fueter_polya_count_le_pairing_count q t hN)
            (hu g) (EffectiveSubspace_1.NumberFieldCoordinates.integer_invariant_nonneg _) (Nat.cast_nonneg _))
      _ = (packing_scale N q t : ℝ) * pairing_count N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, packing_scale]
          push_cast
          ring
  have hle := (modular_size_mul_le ψ _).trans (add_le_add hψ ((lie_hom_sum _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := half_inverse_mul_defects_le_one N q d t
  have hw : ((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t : ℝ) +
      (packing_scale N q t : ℝ) * pairing_count N q t * (8 * d * N + 8) ≤ initial_kappa_bound N q d t := by
    unfold initial_kappa_bound
    push_cast
    have h_ne_zero_861 : (0 : ℝ) ≤ kappa11_1 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ lie_derivation_defects N q d t := Nat.cast_nonneg _
    have h_loc_4851 : (0 : ℝ) ≤ kappa11_1 N q d t * lie_derivation_defects N q d t := mul_nonneg h_ne_zero_861 he0
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc translated_modular_norm.lie_hom_of_commutator (ψ * ∏ g, eva_110 g ^ fueter_polya_count N q t)
      ≤ ((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) * J +
        (packing_scale N q t : ℝ) * pairing_count N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t : ℝ) +
        (packing_scale N q t : ℝ) * pairing_count N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (initial_kappa_bound N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw blo_104

theorem auxiliary_matrix_place_estimate {N q d t u : ℕ} (hN : 2 ≤ N) (exists_normalized_moment_derivative : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_loc_6440 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (blo_104 : 0 ≤ J) (hI : ArchimedeanMatrixData N q d t B h_loc_6440 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {eva_110 : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : FinitePlaceMatrixData N q d t B T a y o J eva_110 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {sec_103 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : DistinctIndexBounds N q d t u y o' J j₁ j₂ sec_103 M₀ a' cc gg s₀ t₀ h') (l : auxiliary_variable_index_1 N q d) :
    translated_modular_norm.lie_hom_of_commutator (integral_matrix_parameters (t := t) B (infinite_place_index num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ l) ≤
      auxiliary_variable_weight_2 N q d t (enumerated_place_coefficient num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_loc_14296 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ initial_kappa_bound N q d t := by
    exact_mod_cast linear_le_initial_kappa (q := q) (t := t) (by omega)
  push_cast at h_loc_14296
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show translated_modular_norm.lie_hom_of_commutator (y b i) ≤ 2 * J
    have h_loc_9582 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.coordinate_norm_le b i]
  · exact hI.epsilon_norm_le ρ
  · show translated_modular_norm.lie_hom_of_commutator (ε ρ * ∑ j, B (infinite_place_index num h_loc_6440 ρ) i j * y b j) ≤
      (2 * kappa11_1 N q d t + enumerated_place_coefficient num c ρ i + 1 / (2 * lie_derivation_defects N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [place_reindex_apply hI.inj, extend_place_apply hI.inj]
      exact hI.epsilon_mul_sum_norm_le w i b
    · rw [hI.zero ρ hρ, zero_mul, lie_hom_map_zero, extend_place_outside_range c hρ, add_zero]
      exact mul_nonneg (by positivity) blo_104
  · show translated_modular_norm.lie_hom_of_commutator (ε ρ * θ) ≤
      (3 * kappa11_1 N q d t - (kappa9_1 N q t * ∑ i, enumerated_place_coefficient num c ρ i + N * kappa8_1 N q) +
          1 / (2 * lie_derivation_defects N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [extend_place_apply hI.inj]
      exact hI.epsilon_mul_theta_norm_le w
    · rw [hI.zero ρ hρ, zero_mul, lie_hom_map_zero]
      simp only [extend_place_outside_range c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8_1 N q : ℕ) : ℝ) ≤ kappa11_1 N q d t := by
        exact_mod_cast mul_kappa_eight_le_kappa_eleven (t := t) exists_normalized_moment_derivative
      push_cast at hA
      have t0 := (half_inverse_mul_defects_le_one N q d t).1
      have h_ne_zero_861 : (0 : ℝ) ≤ kappa11_1 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) blo_104
  · show translated_modular_norm.lie_hom_of_commutator (eva_110 g) ≤ (initial_kappa_bound N q d t : ℝ) * J
    exact (hF.upper_bound_eq g).trans (mul_le_mul_of_nonneg_right h_loc_14296 blo_104)
  · exact hF.restricted_bound_eq x
  · exact hF.local_data_eq g
  · fin_cases k
    · exact hI.theta_norm_le
    · exact hI.scaled_sum_norm_le
    · exact auxiliary_factor_bound (by omega) blo_104 hI.scaled_sum_norm_le hF.upper_bound_eq
    · exact hP.size_bound_eq
    · exact hP.size_bound
    · exact hP.integer_ring_witness_eq
    · exact hP.left_bound_eq
    · exact hP.right_bound_eq

theorem integral_matrix_estimate_1 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    translated_modular_norm.lie_hom_of_commutator (B f).det ≤ (N : ℝ) * N + N * Real.log (integral_matrix_family_height B) := by
  have h_ne_zero_173 : 0 < integral_matrix_family_height B := lt_of_lt_of_le one_pos (one_le_matrix_family_height B)
  have exh_100 : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (one_le_matrix_family_height B)
  refine generator_bound_of_house_le _ (by positivity) ?_
  have h := house_det_le (B f) (fun i j => entry_house_le_matrix_height B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (integral_matrix_family_height B)) N, Real.exp_log h_ne_zero_173]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_sq N) (pow_nonneg h_ne_zero_173.le _)

end Field

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
