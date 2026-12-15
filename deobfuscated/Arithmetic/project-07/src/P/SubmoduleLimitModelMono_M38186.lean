module
public import P.KernelEmbeddingEstimate_M95409

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.RelativeNumberFields
open Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma submodule_limit_model_mono_1 {t y : K} {g g' : ℕ} {H H' : ℝ} {f : K} (hf : SubmoduleLimitModel F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : SubmoduleLimitModel F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_le_2249.trans hg,
    fun i j => (h_loc_8034 i j).trans hH, fun j => (h_ne_zero_85 j).trans hH, he⟩

lemma height_zero_le_zero : ht (0 : F) ≤ 0 := by
  simpa using ht_sum_le_log_card_add_sum_ht (∅ : Finset ℕ) (fun _ => (0 : F))

lemma height_sum_le_log_card_add_1 {ι : Type*} (s : Finset ι) (x : ι → F) {M : ℝ}
    (hx : ∀ i ∈ s, ht (x i) ≤ M) : ht (∑ i ∈ s, x i) ≤ Real.log s.card + s.card * M := by
  refine (ht_sum_le_log_card_add_sum_ht s x).trans ?_
  have := Finset.sum_le_card_nsmul s (fun i => ht (x i)) M hx
  simp only [nsmul_eq_mul] at this
  linarith

lemma genus_factors_le_shifted_power (g : ℕ) :
    2 * (2 * g + 1) ^ 2 ≤ (g + 2) ^ (g + 2) ∧ 4 * (2 * g + 1) ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    have h_lt_382 : 16 ≤ (g + 2) ^ 2 := by nlinarith
    constructor <;> nlinarith

lemma log_two_mul_add_one_bounds (g : ℕ) :
    0 ≤ Real.log (2 * g + 1) ∧ Real.log (2 * g + 1) ≤ 2 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 1 by positivity)
  linarith

lemma log_height_coeff_mul_le {p q : F[X]} {d : ℕ} {h k : ℝ} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hph : ∀ j, ht (p.coeff j) ≤ h) (h_le_3097 : ∀ j, ht (q.coeff j) ≤ k)
    (h0 : 0 ≤ h) (com_109 : 0 ≤ k) (j : ℕ) :
    ht ((p * q).coeff j) ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by
  obtain ⟨h_lt_325, -⟩ := log_two_mul_add_one_bounds d
  have hR : 0 ≤ Real.log (2 * d + 1) + (2 * d + 1) * (h + k) := by positivity
  by_cases hj : j ≤ 2 * d
  · rw [coeff_mul]
    refine (height_sum_le_log_card_add_1 _ _ (M := h + k) fun x _ =>
      (height_mul_le _ _).trans (add_le_add (hph _) (h_le_3097 _))).trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((j + 1 : ℕ) : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * d + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc)
      (mul_le_mul_of_nonneg_right hc (by linarith))
  · rw [coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hq)) (by omega))]
    exact height_zero_le_zero.trans hR

lemma submodule_limit_model_add (hG : Num_100 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : SubmoduleLimitModel F t y g H a) (hb : SubmoduleLimitModel F t y g H b) : SubmoduleLimitModel F t y (G g) (G g * (1 + H)) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, h_arg_12358, h_arg_5053, h_arg_11618, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, h_arg_8708, h_arg_4328, h_arg_12034, he₂⟩ := hb
  obtain ⟨h_lt_325, hL⟩ := log_two_mul_add_one_bounds g
  obtain ⟨s1, s2⟩ := genus_factors_le_shifted_power g
  have h_le_422 := hG.2 g
  have exists_weighted_homogeneous_monic_relation : 2 * g ≤ G g := by nlinarith
  have hβ : (4 * (2 * g + 1) : ℝ) ≤ G g := by exact_mod_cast s2.trans h_le_422
  have h_loc_5194 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨A₁ * C B₂ + A₂ * C B₁, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₁.1.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_mul_C, coeff_mul_C]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · rw [coeff_add, coeff_mul_C, coeff_mul_C, coeff_add]
    refine (ht_add_le_add_log_two_1 _ _).trans ?_
    have h1 := log_height_coeff_mul_le (hA₁.2 i) h_arg_8708 (h_arg_5053 i) h_arg_12034 hH hH j
    have h2 := log_height_coeff_mul_le (hA₂.2 i) h_arg_12358 (h_arg_4328 i) h_arg_11618 hH hH j
    nlinarith
  · have h1 := log_height_coeff_mul_le h_arg_12358 h_arg_8708 h_arg_11618 h_arg_12034 hH hH j
    nlinarith
  · rw [eval₂_add, eval₂_mul, eval₂_mul, ← he₁, ← he₂, eval₂_C, eval₂_C]
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

lemma height_coeff_mul_bivariate {A₁ A₂ : F[X][X]} {g : ℕ} {H : ℝ} (hA₁ : DegreeLe_1 A₁ g)
    (hA₂ : DegreeLe_1 A₂ g) (h_arg_5053 : ∀ i j, ht ((A₁.coeff i).coeff j) ≤ H)
    (h_arg_4328 : ∀ i j, ht ((A₂.coeff i).coeff j) ≤ H) (hH : 0 ≤ H) (i j : ℕ) :
    ht (((A₁ * A₂).coeff i).coeff j) ≤
      Real.log (2 * g + 1) + (2 * g + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) := by
  obtain ⟨h_lt_325, -⟩ := log_two_mul_add_one_bounds g
  have hR : 0 ≤ Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := by positivity
  by_cases hi : i ≤ 2 * g
  · have h_loc_5629 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
        ht ((A₁.coeff x.1 * A₂.coeff x.2).coeff j) ≤
          Real.log (2 * g + 1) + (2 * g + 1) * (H + H) := fun x _ =>
      log_height_coeff_mul_le (hA₁.2 x.1) (hA₂.2 x.2) (h_arg_5053 x.1) (h_arg_4328 x.2) hH hH j
    have hs := height_sum_le_log_card_add_1 _ _ h_loc_5629
    rw [coeff_mul, finsetSum_coeff]
    refine hs.trans ?_
    rw [Finset.Nat.card_antidiagonal]
    have hc : ((i + 1 : ℕ) : ℝ) ≤ 2 * g + 1 := by exact_mod_cast (by omega : i + 1 ≤ 2 * g + 1)
    exact add_le_add (Real.log_le_log (by positivity) hc) (mul_le_mul_of_nonneg_right hc hR)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hA₁.1 hA₂.1)) (by omega)), coeff_zero]
    refine height_zero_le_zero.trans ?_
    positivity

lemma submodule_limit_model_mul (hG : Num_100 G) {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) {a b : K}
    (ha : SubmoduleLimitModel F t y g H a) (hb : SubmoduleLimitModel F t y g H b) : SubmoduleLimitModel F t y (G g) (G g * (1 + H)) (a * b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, h_arg_12358, h_arg_5053, h_arg_11618, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, h_arg_8708, h_arg_4328, h_arg_12034, he₂⟩ := hb
  obtain ⟨h_lt_325, hL⟩ := log_two_mul_add_one_bounds g
  obtain ⟨s1, s2⟩ := genus_factors_le_shifted_power g
  have h_le_422 := hG.2 g
  have exists_weighted_homogeneous_monic_relation : 2 * g ≤ G g := by nlinarith
  have hβ : (2 * (2 * g + 1) ^ 2 : ℝ) ≤ G g := by exact_mod_cast s1.trans h_le_422
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have p1 := mul_le_mul_of_nonneg_right hβ hH
  have p2 : (2 * g + 1) * Real.log (2 * g + 1) ≤ (2 * g + 1) * (2 * g) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  refine ⟨A₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_,
    fun i j => ?_, fun j => ?_, ?_⟩
  · exact natDegree_mul_le.trans (by have := hA₁.1; have := hA₂.1; omega)
  · rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
    have := hA₁.2 x.1; have := hA₂.2 x.2; omega
  · exact natDegree_mul_le.trans (by omega)
  · refine (height_coeff_mul_bivariate hA₁ hA₂ h_arg_5053 h_arg_4328 hH i j).trans ?_
    have e : (2 * (g : ℝ) + 1) * (Real.log (2 * g + 1) + (2 * g + 1) * (H + H)) =
        (2 * g + 1) * Real.log (2 * g + 1) + 2 * (2 * g + 1) ^ 2 * H := by ring
    rw [e]
    nlinarith
  · have h1 := log_height_coeff_mul_le h_arg_12358 h_arg_8708 h_arg_11618 h_arg_12034 hH hH j
    have bracket_quadratic_form_le : (2 * g + 1 : ℝ) ≤ (2 * g + 1) ^ 2 := by nlinarith
    have definable_formula_exists_arrays : (2 * g + 1 : ℝ) * (H + H) ≤ 2 * (2 * g + 1) ^ 2 * H := by nlinarith
    nlinarith
  · rw [eval₂_mul, ← he₁, ← he₂]
    simp only [map_mul]
    ring

lemma uniform_basis_bound_const_mul {G : ℕ → ℕ} (hG : Num_100 G) {B : F[X]} {V : F[X][X]}
    {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (mem_bot_of_is_algebraic : g ≤ c) (h_le_2249 : B.natDegree ≤ g)
    (h_ne_zero_85 : ∀ j, ht (B.coeff j) ≤ H) (hV : UniformBasisBound V c (c * (1 + H))) :
    UniformBasisBound (C B * V) (G c) (G c * (1 + H)) := by
  have ten_101 : (2 * c + 1) * (c + 2) ≤ G c := by
    refine le_trans ?_ (hG.2 c)
    have h1 : 2 * c + 1 ≤ (c + 2) ^ (c + 1) := by
      rcases c with _ | c
      · simp
      · have : (c + 1 + 2) ^ 2 ≤ (c + 1 + 2) ^ (c + 1 + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    calc (2 * c + 1) * (c + 2) ≤ (c + 2) ^ (c + 1) * (c + 2) := Nat.mul_le_mul_right _ h1
      _ = (c + 2) ^ (c + 2) := by ring
  have combine_polynomial_atlases : 2 * c ≤ G c := le_trans (by nlinarith) ten_101
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hV.1.1.trans (by omega))
  · rw [coeff_C_mul]
    exact (natDegree_mul_le).trans (by have := hV.1.2 i; omega)
  · rw [coeff_C_mul]
    have hne_106 : (0 : ℝ) ≤ G c * (1 + H) := by positivity
    by_cases hj : g + c < j
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le) (by have := hV.1.2 i; omega))]
      have := ht_nat_cast_le_mul_log_two (F := F) 0
      simp only [Nat.cast_zero, Real.log_zero] at this
      linarith
    · replace hj := not_lt.mp hj
      rw [coeff_mul]
      refine (ht_sum_le_log_card_add_sum_ht _ _).trans ?_
      have h_loc_5629 : ∀ x : ℕ × ℕ,
          ht (B.coeff x.1 * (V.coeff i).coeff x.2) ≤ H + c * (1 + H) := fun x =>
        (height_mul_le _ _).trans (add_le_add (h_ne_zero_85 _) (hV.2 _ _))
      refine (add_le_add le_rfl (Finset.sum_le_sum fun x _ => h_loc_5629 x)).trans ?_
      rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * c + 1 := by exact_mod_cast (by omega : j + 1 ≤ 2 * c + 1)
      have exh_100 : Real.log ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ)) (by positivity)
        linarith
      have h_loc_21464 : ((2 * c + 1 : ℕ) : ℝ) * ((c + 2 : ℕ) : ℝ) ≤ G c := by exact_mod_cast ten_101
      push_cast at h_loc_21464 hj1 exh_100 ⊢
      have hc : (0 : ℝ) ≤ c := by positivity
      have e1 : Real.log (↑j + 1) + (↑j + 1) * (H + ↑c * (1 + H)) ≤
          (↑j + 1) * ((1 + c) * (1 + H)) := by nlinarith
      have e2 : (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * (c + 2) * (1 + H) := by
        have : (1 + (c : ℝ)) ≤ c + 2 := by linarith
        have h_loc_9798 : (0 : ℝ) ≤ 1 + H := by linarith
        calc (↑j + 1) * ((1 + (c : ℝ)) * (1 + H)) ≤ (2 * c + 1) * ((c + 2) * (1 + H)) := by
              apply mul_le_mul hj1 (mul_le_mul_of_nonneg_right this h_loc_9798) (by positivity)
                (by positivity)
          _ = (2 * c + 1) * (c + 2) * (1 + H) := by ring
      have spe_100 : (2 * (c : ℝ) + 1) * (c + 2) * (1 + H) ≤ G c * (1 + H) :=
        mul_le_mul_of_nonneg_right h_loc_21464 (by linarith)
      linarith

lemma submodule_limit_model_inv_1 (hG : Num_100 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : IntegralProjectiveFamily P t y)
    (hP : DegreeLe_1 P g) (h_loc_14008 : height_1 P ≤ H) {a : K} (ha : SubmoduleLimitModel F t y g H a) :
    SubmoduleLimitModel F t y (G^[4] g) (G^[4] g * (1 + H)) a⁻¹ := by
  have hH : 0 ≤ H := (coeff_height_le_binary_height P 0 0).1.trans h_loc_14008
  have hc0 : (0 : ℝ) ≤ G^[4] g * (1 + H) := by positivity
  have hz : ht (0 : F) ≤ 0 := by
    have := ht_nat_cast_le_mul_log_two (F := F) 0
    simpa using this
  have ho : ht (1 : F) ≤ 0 := by
    have := ht_nat_cast_le_mul_log_two (F := F) 1
    simpa using this
  have mono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij =>
    (polynomial_presentation_property G hG).2.2.2.1 i j g g hij le_rfl
  obtain ⟨A, B, hB, hA, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := ha
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, fun i j => ?_, fun j => ?_,
      by simp⟩
    · simpa using hz.trans hc0
    · rw [coeff_one]
      split_ifs
      · exact ho.trans hc0
      · exact hz.trans hc0
  · have hBt : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
    have h_ne_zero_861 : chart_pair_evaluation t y A ≠ 0 := by
      rw [chart_pair_evaluation, ← he]
      exact mul_ne_zero hBt ha0
    have hPs : UniformBasisBound P g H := ⟨hP, fun i j => (coeff_height_le_binary_height P i j).2.trans h_loc_14008⟩
    have hAs : UniformBasisBound A g H := ⟨hA, h_loc_8034⟩
    obtain ⟨V, R, hR, hV, projective_scalar_extension, h_le_2823⟩ := kernel_embedding_estimate hG hM hPs hAs hH h_ne_zero_861
    have neg_three_quarters_lt_im : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    have key := uniform_basis_bound_const_mul hG hH (mono 0 3 (by norm_num)) h_le_2249 h_ne_zero_85 hV
    rw [← neg_three_quarters_lt_im] at key
    have h_loc_13445 : R.natDegree ≤ G^[3] g := by simpa using projective_scalar_extension.1.2 0
    have h_loc_1005 : ((G^[3] g : ℕ) : ℝ) * (1 + H) ≤ G^[4] g * (1 + H) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast mono 3 4 (by norm_num)) (by linarith)
    refine ⟨C B * V, R, hR, key.1, h_loc_13445.trans (mono 3 4 (by norm_num)), key.2,
      fun j => ?_, ?_⟩
    · have := projective_scalar_extension.2 0 j
      simp only [coeff_C_zero] at this
      exact this.trans h_loc_1005
    · have h_loc_18169 : chart_pair_evaluation t y V * (aeval t B * a) = aeval t R := by rw [he]; exact h_le_2823
      rw [eval₂_mul, eval₂_C]
      change aeval t R * a⁻¹ = aeval t B * chart_pair_evaluation t y V
      rw [← h_loc_18169]
      field_simp

def iterated_polynomial_transform (A : F[X][X]) : F[X][X] := A.sum fun n c => monomial n (derivative c)

omit [NumberField F] in
lemma coeff_derivative_add (A B : F[X][X]) :
    iterated_polynomial_transform (A + B) = iterated_polynomial_transform A + iterated_polynomial_transform B := by
  unfold iterated_polynomial_transform
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

omit [NumberField F] in
lemma coeff_derivative_monomial_2 (n : ℕ) (c : F[X]) :
    iterated_polynomial_transform (monomial n c) = monomial n (derivative c) := by
  unfold iterated_polynomial_transform
  exact Polynomial.sum_monomial_index _ _ (by simp)

omit [NumberField F] in
lemma coeff_inner_derivative (A : F[X][X]) (i : ℕ) :
    (iterated_polynomial_transform A).coeff i = derivative (A.coeff i) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [coeff_derivative_add, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n c =>
    rw [coeff_derivative_monomial_2, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

omit [NumberField F] in
lemma chart_evaluation_chain_rule {D : Derivation F K K} {t y : K} (hD : D t = 1) (A : F[X][X]) :
    D (chart_pair_evaluation t y A) =
      chart_pair_evaluation t y (iterated_polynomial_transform A) + chart_pair_evaluation t y (derivative A) * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [chart_pair_evaluation, eval₂_add, map_add, coeff_derivative_add] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n c =>
    simp only [chart_pair_evaluation, coeff_derivative_monomial_2, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Derivation.map_aeval, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [NumberField F] in
lemma chart_derivative_relation_1 {P : F[X][X]} {D : Derivation F K K} {t y : K}
    (hM : IntegralProjectiveFamily P t y) (hD : D t = 1) :
    D y * chart_pair_evaluation t y (derivative P) = -chart_pair_evaluation t y (iterated_polynomial_transform P) := by
  have h0 : chart_pair_evaluation t y P = 0 := hM.root
  have := chart_evaluation_chain_rule (D := D) (y := y) hD P
  rw [h0, map_zero] at this
  linear_combination -this

lemma height_zero_2 : ht (0 : F) = 0 := by
  simp [AbcStatement_1.ht]

lemma height_derivative_coeff {c : F} {i d : ℕ} {h : ℝ} (hc : ht c ≤ h) (h0 : 0 ≤ h)
    (hcz : d < i + 1 → c = 0) : ht (c * ((i : F) + 1)) ≤ Real.log (d + 1) + h := by
  by_cases hi : i + 1 ≤ d
  · have h1 : ht ((i : F) + 1) ≤ Real.log ((i : ℝ) + 1) := by
      have := ht_nat_cast_le_mul_log_two (F := F) (i + 1); push_cast at this; exact this
    have hl : Real.log ((i : ℝ) + 1) ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ d + 1))
    linarith [height_mul_le c ((i : F) + 1)]
  · rw [hcz (by omega), zero_mul, height_zero_2]
    have : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    linarith

lemma uniform_basis_bound_derivative {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : UniformBasisBound X d h) (h0 : 0 ≤ h) :
    UniformBasisBound (derivative X) d (Real.log (d + 1) + h) := by
  have e : ∀ i : ℕ, ((i : F[X]) + 1) = C ((i : F) + 1) := fun i => by simp
  refine ⟨⟨(natDegree_derivative_le X).trans (by have := hX.1.1; omega), fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_derivative, e]
    exact (natDegree_mul_C_le _ _).trans (hX.1.2 (i + 1))
  · rw [coeff_derivative, e, coeff_mul_C]
    refine height_derivative_coeff (hX.2 (i + 1) j) h0 fun hi => ?_
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 hi), coeff_zero]

lemma uniform_basis_bound_coeff_derivative {X : F[X][X]} {d : ℕ} {h : ℝ} (hX : UniformBasisBound X d h)
    (h0 : 0 ≤ h) : UniformBasisBound (iterated_polynomial_transform X) d (Real.log (d + 1) + h) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun i j => ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [coeff_inner_derivative,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hX.1.1 (by exact_mod_cast hi)), derivative_zero]
  · rw [coeff_inner_derivative]
    exact (natDegree_derivative_le _).trans (by have := hX.1.2 i; omega)
  · rw [coeff_inner_derivative, coeff_derivative]
    refine height_derivative_coeff (hX.2 i (j + 1)) h0 fun hj => ?_
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hX.1.2 i) hj)

lemma uniform_basis_bound_const_derivative {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d)
    (hh : ∀ j, ht (B.coeff j) ≤ h) (h0 : 0 ≤ h) :
    UniformBasisBound (C (derivative B)) d (Real.log (d + 1) + h) := by
  refine uniform_basis_bound_const ((natDegree_derivative_le B).trans (by omega)) (fun j => ?_)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
        linarith)
  rw [coeff_derivative]
  exact height_derivative_coeff (hh (j + 1)) h0 fun hj => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj)

lemma uniform_basis_bound_window (hG : Num_100 G) {X : F[X][X]} {g : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : UniformBasisBound X g (Real.log (g + 1) + H)) : UniformBasisBound X (G^[1] g) (G^[1] g * (1 + H)) := by
  have h1 : g + 1 ≤ G^[1] g := by simpa using (polynomial_presentation_property G hG).1 g
  have h1r : (g : ℝ) + 1 ≤ G^[1] g := by exact_mod_cast h1
  refine hX.mono (by omega) ?_
  have hl : Real.log (g + 1) ≤ g := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity); linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1r) (by linarith : (0 : ℝ) ≤ 1 + H),
    mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) hH]

lemma uniform_basis_bound_mono_iterate (hG : Num_100 G) {X : F[X][X]} {g k k' : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ k') (hX : UniformBasisBound X (G^[k] g) (G^[k] g * (1 + H))) :
    UniformBasisBound X (G^[k'] g) (G^[k'] g * (1 + H)) := by
  have hm : G^[k] g ≤ G^[k'] g := (polynomial_presentation_property G hG).2.2.2.1 k k' g g hk le_rfl
  refine hX.mono hm ?_
  have : (G^[k] g : ℝ) ≤ G^[k'] g := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right this (by linarith)

lemma uniform_basis_bound_iterate_1 (hG : Num_100 G) {X : F[X][X]} {g k j : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hkj : k < j) (hX : UniformBasisBound X (G^[j] g) (G^[j] g * (1 + G^[k] g * (1 + H)))) :
    UniformBasisBound X (G^[j + 1] g) (G^[j + 1] g * (1 + H)) := by
  have block_diagonal_adjoint := polynomial_presentation_property G hG
  have hj : G^[j] g ≤ G^[j + 1] g := block_diagonal_adjoint.2.2.2.1 j (j + 1) g g (by omega) le_rfl
  have hk : G^[k] g + 1 ≤ G^[j] g := by
    have h1 : G^[k] g < G (G^[k] g) := block_diagonal_adjoint.1 _
    have h2 : G (G^[k] g) ≤ G^[j] g := by
      rw [← Function.iterate_succ_apply' G k g]
      exact block_diagonal_adjoint.2.2.2.1 (k + 1) j g g hkj le_rfl
    omega
  have hsq : G^[j] g * G^[j] g ≤ G^[j + 1] g := (block_diagonal_adjoint.2.2.2.2.1 j g _ _ le_rfl le_rfl).2.1
  refine hX.mono hj ?_
  have h_loc_23798 : (G^[k] g : ℝ) + 1 ≤ G^[j] g := by exact_mod_cast hk
  have h_loc_16301 : (G^[j] g : ℝ) * G^[j] g ≤ G^[j + 1] g := by exact_mod_cast hsq
  have h_lt_325 : (0 : ℝ) ≤ G^[k] g := Nat.cast_nonneg _
  have h_loc_4113 : (0 : ℝ) ≤ G^[j] g := Nat.cast_nonneg _
  calc (G^[j] g : ℝ) * (1 + G^[k] g * (1 + H))
      ≤ G^[j] g * ((G^[k] g + 1) * (1 + H)) := by gcongr; nlinarith
    _ ≤ G^[j] g * (G^[j] g * (1 + H)) := by gcongr
    _ ≤ G^[j + 1] g * (1 + H) := by rw [← mul_assoc]; gcongr

lemma uniform_basis_bound_mul (hG : Num_100 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : UniformBasisBound X (G^[k] g) (G^[k] g * (1 + H))) (hY : UniformBasisBound Y (G^[k] g) (G^[k] g * (1 + H))) :
    UniformBasisBound (X * Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := uniform_basis_bound_mul_1 hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact uniform_basis_bound_iterate_1 hG hH (Nat.lt_succ_self k) this

lemma uniform_basis_bound_add_1 (hG : Num_100 G) {X Y : F[X][X]} {g k : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hX : UniformBasisBound X (G^[k] g) (G^[k] g * (1 + H))) (hY : UniformBasisBound Y (G^[k] g) (G^[k] g * (1 + H))) :
    UniformBasisBound (X + Y) (G^[k + 2] g) (G^[k + 2] g * (1 + H)) := by
  have h0 : (0 : ℝ) ≤ G^[k] g * (1 + H) := by positivity
  have := uniform_basis_bound_add hG hX hY h0
  rw [← Function.iterate_succ_apply' G k g] at this
  exact uniform_basis_bound_iterate_1 hG hH (Nat.lt_succ_self k) this

lemma limit_model_normalized_derivation (hG : Num_100 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ} (hM : IntegralProjectiveFamily P t y)
    (hP : DegreeLe_1 P g) (h_loc_14008 : height_1 P ≤ H) {D : Derivation F K K} (hD : D t = 1) {a : K}
    (ha : SubmoduleLimitModel F t y g H a) : SubmoduleLimitModel F t y (G^[12] g) (G^[12] g * (1 + H)) (D a) := by
  obtain ⟨A, B, hB, valuation_test_element, h_le_2249, h_loc_8034, h_ne_zero_85, he⟩ := ha
  have hH : 0 ≤ H := (coeff_height_le_binary_height P 0 0).1.trans h_loc_14008
  have hPs : UniformBasisBound P g H := ⟨hP, fun i j => (coeff_height_le_binary_height P i j).2.trans h_loc_14008⟩
  have hAs : UniformBasisBound A g H := ⟨valuation_test_element, h_loc_8034⟩
  have hBs : UniformBasisBound (C B) g H := uniform_basis_bound_const h_le_2249 h_ne_zero_85 hH
  have exh_100 : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  have base : ∀ {X : F[X][X]}, UniformBasisBound X g H → UniformBasisBound X (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => uniform_basis_bound_window hG hH (hX.mono le_rfl (by linarith))
  have lift_radius : ∀ {X : F[X][X]}, UniformBasisBound X g H →
      UniformBasisBound (derivative X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => uniform_basis_bound_window hG hH (uniform_basis_bound_derivative hX hH)
  have polynomial_bound_transform : ∀ {X : F[X][X]}, UniformBasisBound X g H →
      UniformBasisBound (iterated_polynomial_transform X) (G^[1] g) (G^[1] g * (1 + H)) :=
    fun hX => uniform_basis_bound_window hG hH (uniform_basis_bound_coeff_derivative hX hH)
  have hB' : UniformBasisBound (C (derivative B)) (G^[1] g) (G^[1] g * (1 + H)) :=
    uniform_basis_bound_window hG hH (uniform_basis_bound_const_derivative h_le_2249 h_ne_zero_85 hH)
  have exists_minor_with_bounded_coordinates_1 : UniformBasisBound (derivative P * iterated_polynomial_transform A) (G^[3] g) (G^[3] g * (1 + H)) :=
    uniform_basis_bound_mul hG hH (lift_radius hPs) (polynomial_bound_transform hAs)
  have log_product_ratio_le_matrix_bound : UniformBasisBound (derivative A * iterated_polynomial_transform P) (G^[3] g) (G^[3] g * (1 + H)) :=
    uniform_basis_bound_mul hG hH (lift_radius hAs) (polynomial_bound_transform hPs)
  have sum_finite_place_le_height : UniformBasisBound (derivative P * iterated_polynomial_transform A + -(derivative A * iterated_polynomial_transform P))
      (G^[5] g) (G^[5] g * (1 + H)) := uniform_basis_bound_add_1 hG hH exists_minor_with_bounded_coordinates_1 (uniform_basis_bound_neg log_product_ratio_le_matrix_bound)
  have spanning_family_vanishing_criterion : UniformBasisBound (C B * (derivative P * iterated_polynomial_transform A +
      -(derivative A * iterated_polynomial_transform P))) (G^[7] g) (G^[7] g * (1 + H)) :=
    uniform_basis_bound_mul hG hH (uniform_basis_bound_mono_iterate hG hH (by norm_num) (base hBs)) sum_finite_place_le_height
  have dedekind_integrality_condition_5 : UniformBasisBound (derivative P * A) (G^[3] g) (G^[3] g * (1 + H)) :=
    uniform_basis_bound_mul hG hH (lift_radius hPs) (base hAs)
  have box_residue : UniformBasisBound (C (derivative B) * (derivative P * A)) (G^[5] g) (G^[5] g * (1 + H)) :=
    uniform_basis_bound_mul hG hH (uniform_basis_bound_mono_iterate hG hH (by norm_num) hB') dedekind_integrality_condition_5
  have hN : UniformBasisBound (C B * (derivative P * iterated_polynomial_transform A +
      -(derivative A * iterated_polynomial_transform P)) + -(C (derivative B) * (derivative P * A)))
      (G^[9] g) (G^[9] g * (1 + H)) :=
    uniform_basis_bound_add_1 hG hH spanning_family_vanishing_criterion (uniform_basis_bound_neg (uniform_basis_bound_mono_iterate hG hH (by norm_num) box_residue))
  have M0 : UniformBasisBound (C B * C B) (G^[1] g) (G^[1] g * (1 + H)) := by
    simpa using uniform_basis_bound_mul_1 hG hBs hBs hH
  have hMs : UniformBasisBound (C B * C B * derivative P) (G^[3] g) (G^[3] g * (1 + H)) :=
    uniform_basis_bound_mul hG hH M0 (lift_radius hPs)
  have h_loc_4302 : UniformBasisBound P (G^[3] g) (G^[3] g * (1 + H)) :=
    uniform_basis_bound_mono_iterate hG hH (by norm_num) (base hPs)
  have leibniz_defect_le_1 : ∀ X Y : F[X][X], chart_pair_evaluation t y (X * Y) = chart_pair_evaluation t y X * chart_pair_evaluation t y Y :=
    fun X Y => eval₂_mul _ _
  have eA : ∀ X Y : F[X][X], chart_pair_evaluation t y (X + Y) = chart_pair_evaluation t y X + chart_pair_evaluation t y Y :=
    fun X Y => eval₂_add _ _
  have lie_adjoint_matrix : ∀ X : F[X][X], chart_pair_evaluation t y (-X) = -chart_pair_evaluation t y X := fun X => by simp only [chart_pair_evaluation, eval₂_neg]
  have assemble_modular_levels : ∀ Z : F[X], chart_pair_evaluation t y (C Z) = aeval t Z := fun Z => eval₂_C _ _
  have analytic_polynomial_condition_of_special_linear : aeval t B ≠ 0 := fun h => hM.transcendental ⟨B, hB, h⟩
  have measure_bound_1 : chart_pair_evaluation t y (derivative P) ≠ 0 := chart_derivative_ne_zero_1 hM
  have first_period_eq : chart_pair_evaluation t y (C B * C B * derivative P) ≠ 0 := by
    rw [leibniz_defect_le_1, leibniz_defect_le_1, assemble_modular_levels]; exact mul_ne_zero (mul_ne_zero analytic_polynomial_condition_of_special_linear analytic_polynomial_condition_of_special_linear) measure_bound_1
  obtain ⟨V, R, hR, hVs, hRs, h_diff_65⟩ := kernel_embedding_estimate hG hM h_loc_4302 hMs (by positivity) first_period_eq
  rw [← Function.iterate_add_apply] at hVs hRs
  have h_loc_15113 := uniform_basis_bound_iterate_1 hG hH (by norm_num : 3 < 3 + 3) hVs
  have h_loc_20930 := uniform_basis_bound_iterate_1 hG hH (by norm_num : 3 < 3 + 3) hRs
  have h_le_1346 : UniformBasisBound V (G^[9] g) (G^[9] g * (1 + H)) := uniform_basis_bound_mono_iterate hG hH (by norm_num) h_loc_15113
  have h_le_7201 := uniform_basis_bound_mul hG hH h_le_1346 hN
  have h_loc_23834 := uniform_basis_bound_mono_iterate hG hH (by norm_num : 9 + 2 ≤ 12) h_le_7201
  have h_loc_18888 : UniformBasisBound (C R) (G^[12] g) (G^[12] g * (1 + H)) :=
    uniform_basis_bound_mono_iterate hG hH (by norm_num) h_loc_20930
  refine ⟨_, R, hR, h_loc_23834.1, by simpa using h_loc_18888.1.2 0, h_loc_23834.2, fun j => by simpa using h_loc_18888.2 0 j, ?_⟩
  change aeval t B * a = chart_pair_evaluation t y A at he
  have h2 := congrArg D he
  rw [Derivation.leibniz, Derivation.map_aeval, hD, chart_evaluation_chain_rule hD] at h2
  have h3 := chart_derivative_relation_1 (D := D) hM hD
  change aeval t R * D a = chart_pair_evaluation t y _
  rw [← h_diff_65]
  simp only [leibniz_defect_le_1, eA, lie_adjoint_matrix, assemble_modular_levels, smul_eq_mul, mul_one] at h2 h3 ⊢
  linear_combination (chart_pair_evaluation t y V * aeval t B * chart_pair_evaluation t y (derivative P)) * h2
    - (chart_pair_evaluation t y V * aeval t (derivative B) * chart_pair_evaluation t y (derivative P)) * he
    + (chart_pair_evaluation t y V * aeval t B * chart_pair_evaluation t y (derivative A)) * h3

end Corollaries_1.Curves_1.RelativeNumberFields
