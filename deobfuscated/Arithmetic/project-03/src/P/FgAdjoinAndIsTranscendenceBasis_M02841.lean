module

public import P.ExistsBoundedLocalIdealExpansion_M50631
import P.FinitePlaceApproximation_M83253
import P.DistLeOfRareResidueError_M48715

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical ResidueCoordinates
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def support_size_condition {U : Type} [Fintype U] (σ : ℕ) (st : U → finite_support_data) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem finite_weight_expansion {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : MonomialParameters) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → finite_support_data → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h_loc_23654 : ∀ y, rational_weight_condition_1 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = algebraic_independent_of_adjoin_eq_top (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      rational_weight_condition_1 (-p.b) (g y u (some false)) ∧ rational_weight_condition_1 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.AuxiliarySizeBounds h (card U) σ) :
    congruent_at_prime (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, algebraic_independent_of_adjoin_eq_top (I y u))
      (∑ y, ℓ y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)) := by
  set h_loc_6957 : Y → ℚ := fun y => ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set h_loc_1346 : Y → ℚ := fun y => ∑ st : U → finite_support_data,
    algebraic_independent_of_adjoin_eq_top (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, algebraic_independent_of_adjoin_eq_top (I y u) : ℚ) =
      ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u) + h_loc_6957 y + h_loc_1346 y := fun y => by
    simp only [h_loc_6957, h_loc_1346, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_pi_prod_eq_prod_sum]
    refine sum_congr rfl fun st _ => ?_
    rw [support_size_condition, ← one_eq_sum_threshold_indicators fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |h_loc_6957 y| ≤ 1 / 2 ^ h := fun y => by
    refine (abs_weighted_state_sum_le (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have int_109 : ∀ y, rational_weight_condition_1 h (h_loc_1346 y) := fun y => rational_weight_sum fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [indicator_eq_one_of_true hst, one_mul]
      refine support_condition_of_le (rational_weight_of_card_gt (g y) (fun u => (hg y u).1 ▸ rational_weight_indicator _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [indicator_eq_zero_of_not hst, zero_mul]
      exact rational_weight_zero
  obtain ⟨z, hz⟩ : rational_weight_condition_1 0 (∑ y, ℓ y * h_loc_1346 y) :=
    rational_weight_sum fun y _ => support_condition_of_le (rational_weight_mul (h_loc_23654 y) (int_109 y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * h_loc_6957 y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma sum_weighted_states_le {U : Type} [Fintype U] {m u σ : ℕ} (g : U → finite_support_data → DifferentialHeightData) (hg : ∀ v t, isi_100 D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : isi_100 D (∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → finite_support_data, ∏ v, isi_100 D (g v (st v)) :=
        (differential_height_data_sum_le _ _).trans (sum_le_sum fun st _ => nonarchimedean_matrix_mul_bound.trans
          ((mul_le_of_le_one_left (matrix_norm_nonneg _ _) (integral_bound_le_one _)).trans (size_prod_le _ _)))
    _ = ∏ v, ∑ t, isi_100 D (g v t) := sum_pi_prod_eq_prod_sum fun v t => isi_100 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => matrix_norm_nonneg _ _) fun v _ => ?_
        rw [sum_option_bool, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem height_interval_estimate {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : MonomialParameters} (L : Y → DifferentialHeightData) (I : Y → U → Prop)
    (g : Y → U → finite_support_data → DifferentialHeightData) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, LieSupportProjector 0 i (L y))
    (hn : ∑ y, isi_100 D (L y) ≤ 2 ^ c) (hg : ∀ y u, IndicatorDecomposition D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.AuxiliarySizeBounds h u σ) :
    congruent_at_prime (2 / 2 ^ s) (local_derivation_defect_le H i (∑ y, L y * ∏ u, algebraic_independent_of_adjoin_eq_top (I y u)))
      (local_derivation_defect_le H (i + 1) (∑ y, L y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u))) := by
  have h_ne_zero_1097 : ∀ b : Y → DifferentialHeightData, (∀ y, LieSupportProjector i (i + 1) (b y)) →
      local_derivation_defect_le H i (∑ y, L y * b y) = ∑ y, local_derivation_defect_le H i (L y) * ev (b y) := fun b hb =>
    (differential_weight_sum _ _).trans (sum_congr rfl fun y _ => weight_mul_of_support (determinant_bound_add_single le_rfl) (hb y))
  have hep : ∀ y, LieSupportProjector i (i + 1) (∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)) := fun y =>
    LieSupportProjector.pol_100 fun st _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun v _ => (hg y v).f670928 _)
  have exi_115 : ∀ y, ev (∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (differential_weight_sum _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul_congr, eval_residual_proposition, coeff_prod_linear_apply])
  have hℓ : ∑ y, |local_derivation_defect_le H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|local_derivation_defect_le H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => abs_derivation_defect_le hi (hL y)).trans hn
    exact_mod_cast this
  have hA := finite_weight_expansion (s := s) p (fun y => local_derivation_defect_le H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => support_condition_of_le (derivation_defect_support hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : congruent_at_prime (1 / 2 ^ s) (local_derivation_defect_le H i (∑ y, L y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)))
      (local_derivation_defect_le H (i + 1) (∑ y, L y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (LieSupportProjector.pol_100 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, isi_100 D (L y) * 2 ^ (u * (p.m + 2)) :=
          (differential_height_data_sum_le _ _).trans (sum_le_sum fun y _ => nonarchimedean_matrix_mul_bound.trans (mul_le_mul_of_nonneg_left
            (sum_weighted_states_le (g y) (fun v => (hg y v).norm) hU) (matrix_norm_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [h_ne_zero_1097 _ hep] at hT
  rw [h_ne_zero_1097 _ fun y => (is_admissible_scalar.witt_filtration_finset_prod fun v => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top (I y v)).f670928]
  simp only [exi_115] at hT
  simp only [coeff_prod_linear_apply, eval_residual_proposition]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma IndicatorDecomposition.prime_measure_scale_estimate (p : MonomialParameters) : IndicatorDecomposition D i p True fun s => algebraic_independent_of_adjoin_eq_top (s = none) where
  f670928 _ := (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928
  sum := by simp [eval_residual_proposition]
  small := by rw [eval_residual_proposition]; simp
  pole := ⟨0, by rw [eval_residual_proposition]; simp⟩
  div := ⟨0, by rw [eval_residual_proposition]; simp⟩
  norm _ := (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)

lemma IndicatorDecomposition.mono {p p' : MonomialParameters} {I : Prop} {g : finite_support_data → DifferentialHeightData} (h : IndicatorDecomposition D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : IndicatorDecomposition D i p' I g where
  f670928 := h.f670928
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := support_condition_of_le h.pole (by omega)
  div := support_condition_of_le h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem rank_polynomial_matrix_le {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : determinant_product_equations → Prop) (T : X → Y → DifferentialHeightData)
    (hT : weighted_order_ideal n T) (he : ∀ x y, LieSupportProjector 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, sum_nat_abs_coeff_le e ≤ d) :
    ((Matrix.of fun x y => differential_equation_weight P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := rank_factorized_matrix_le (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem card_le_rank_mul_log_aux {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, congruent_at_prime (1 / (16 * card X)) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := card_le_rank_mul_log A hA hc

namespace weighted_order_ideal
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → DifferentialHeightData}
lemma mono (h : weighted_order_ideal n T) (e : n ≤ n') : weighted_order_ideal n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : weighted_order_ideal n T) (e : ∀ x y, T' x y = T x y) : weighted_order_ideal n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : weighted_order_ideal n T) (f : X' → X) (g : Y' → Y) : weighted_order_ideal n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : weighted_order_ideal n T) : weighted_order_ideal n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → DifferentialHeightData) : weighted_order_ideal 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → DifferentialHeightData) : weighted_order_ideal 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → DifferentialHeightData) : weighted_order_ideal (card X) T :=
  ⟨X, inferInstance, fun m x => algebraic_independent_of_adjoin_eq_top (m = x), T, le_rfl, fun x y => (sum_indicator_eq_mul x fun m => T m y).symm⟩
lemma mul (h : weighted_order_ideal n T) (h' : weighted_order_ideal n' T') : weighted_order_ideal (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma valuation_monomial_lt_comparison [Fintype J] {T : J → X → Y → DifferentialHeightData} (h : ∀ j, weighted_order_ideal n (T j)) :
    weighted_order_ideal (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma pol_100 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → DifferentialHeightData} (h : weighted_order_ideal n T) :
    weighted_order_ideal n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end weighted_order_ideal

open W (F)
def CutOutInWeight_1 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → DifferentialHeightData) : Prop :=
  weighted_order_ideal (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight_1
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → DifferentialHeightData}
lemma mono (h : CutOutInWeight_1 sd b T) (e : b ≤ b') : CutOutInWeight_1 sd b' T :=
  weighted_order_ideal.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight_1 sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight_1 sd b T' := by rwa [funext e]
lemma exists_bounded_local_ideal_expansion : CutOutInWeight_1 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma fg_adjoin_and_is_transcendence_basis {h_loc_505 : Λ' → Bool} (h : CutOutInWeight_1 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_loc_505 j = sd i → x j = y j) → g x i = g y i) : CutOutInWeight_1 h_loc_505 b fun x => T (g x) := by
  refine (weighted_order_ideal.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma exists_polynomial_lift_with_support {h_loc_505 : Λ' → Bool} (h : CutOutInWeight_1 sd b T) (r : Λ → Λ') (e : ∀ i, h_loc_505 (r i) = sd i) :
    CutOutInWeight_1 h_loc_505 b fun x => T fun i => x (r i) := h.fg_adjoin_and_is_transcendence_basis _ fun i _ _ H => H _ (e i)
lemma exists_column_choice_for_det_product (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight_1 sd 0 T := by
  rw [CutOutInWeight_1, Real.rpow_zero]
  cases p
  · exact (weighted_order_ideal.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (weighted_order_ideal.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : CutOutInWeight_1 sd b T) (h' : CutOutInWeight_1 sd b' T') : CutOutInWeight_1 sd (b + b') fun x => T x * T' x := by
  rw [CutOutInWeight_1, Real.rpow_add two_pos]
  exact weighted_order_ideal.mul h h'
lemma witt_filtration_finset_prod [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → DifferentialHeightData} (h : ∀ j, CutOutInWeight_1 sd (b j) (T j)) :
    CutOutInWeight_1 sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact exists_column_choice_for_det_product true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma pol_100 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → DifferentialHeightData} (p : Λ' → Bool) (h : CutOutInWeight_1 (Sum.elim sd p) b T) :
    CutOutInWeight_1 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := weighted_order_ideal.pol_100 (weighted_order_ideal.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma transfer_coordinates (i j : Λ) : CutOutInWeight_1 sd (if sd i = sd j then 0 else 1) fun x => algebraic_independent_of_adjoin_eq_top (x i = x j) := by
  split_ifs with hij
  · exact exists_column_choice_for_det_product (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : weighted_order_ideal (2 ^ (1 : ℝ)) fun a c : F => (algebraic_independent_of_adjoin_eq_top (a = c) : DifferentialHeightData) := (weighted_order_ideal.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma valuation_monomial_lt_comparison [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → DifferentialHeightData} (h : ∀ j, CutOutInWeight_1 sd b (T j)) :
    CutOutInWeight_1 sd (b + n) fun x => ∑ j, T j x := by
  refine (weighted_order_ideal.valuation_monomial_lt_comparison h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end CutOutInWeight_1

end
end Ari_102.PolynomialEliminationData
