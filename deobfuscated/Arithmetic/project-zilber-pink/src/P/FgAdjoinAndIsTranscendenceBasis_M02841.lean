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

theorem finite_weight_expansion {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : MonomialParameters) (ℓ : Y → ℚ)
    (I : Y → U → Prop)
    (g : Y → U → finite_support_data → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (h_loc_23654 : ∀ y, rational_weight_condition_1 (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = algebraic_independent_of_adjoin_eq_top (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      rational_weight_condition_1 (-p.b) (g y u (some false)) ∧ rational_weight_condition_1 p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.AuxiliarySizeBounds h (card U) σ) :
    congruent_at_prime (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, algebraic_independent_of_adjoin_eq_top (I y u))
      (∑ y, ℓ y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)) := by
  obtain ⟨hf1, hf2⟩ := hp
  set E := fun y => ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set Z := fun y => ∑ st : U → finite_support_data,
    algebraic_independent_of_adjoin_eq_top (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, ∏ u, (algebraic_independent_of_adjoin_eq_top (I y u) : ℚ) =
      ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u) + E y + Z y := fun y => by
    have e : ∀ u, (algebraic_independent_of_adjoin_eq_top (I y u) : ℚ) = ∑ t, g y u t := fun u => ((hg y u).1).symm
    simp only [E, Z, e, Fintype.prod_sum, ← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun st _ => (one_mul _).symm.trans
      (congrArg (· * _) (one_eq_sum_threshold_indicators (σ := σ) fun b => #{u | st u = some b}))
  have hE : |∑ y, ℓ y * E y| ≤ 1 / 2 ^ s := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (abs_weighted_state_sum_le (g y) (fun u => by
        rw [(hg y u).1, indep_congr_1]; split_ifs <;> simp) fun u => (hg y u).2.1)
        (abs_nonneg _))).trans ?_)
    rw [← sum_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (∑ y, |ℓ y|) * 2 ^ (2 * card U) * 2 ^ s ≤ 2 ^ c * 2 ^ (2 * card U) * 2 ^ s := by gcongr
      _ = 2 ^ (c + 2 * card U + s) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (p.e * σ) := pow_le_pow_right₀ one_le_two (by omega)
  have int_109 : rational_weight_condition_1 0 (∑ y, ℓ y * Z y) := by
    refine rational_weight_sum fun y _ => support_condition_of_le (rational_weight_mul (k' := (p.ζ : ℤ) * σ - p.b * card U)
      (h_loc_23654 y) (rational_weight_sum fun st _ => ?_)) ?_
    · by_cases hs : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
      · rw [indicator_eq_one_of_true hs, one_mul]
        exact rational_weight_of_card_gt (g y) (fun u => by rw [(hg y u).1]; exact rational_weight_indicator _)
          (fun u => (hg y u).2.2.1) (fun u => (hg y u).2.2.2) st hs.2
      · rw [indicator_eq_zero_of_not hs, zero_mul]; exact rational_weight_zero
    · zify at hf2; linarith
  obtain ⟨z, hz⟩ := int_109
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  convert hE using 2
  rw [← hz]
  simp only [hsplit, mul_add, sum_add_distrib]
  ring

private lemma sum_weighted_states_le {U : Type} [Fintype U] {m u σ : ℕ} (g : U → finite_support_data → DifferentialHeightData)
    (hg : ∀ v t, isi_100 D (g v t) ≤ 2 ^ m) (hU : card U ≤ u) :
    isi_100 D (∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) := by
  calc _ ≤ ∑ st : U → finite_support_data, ∏ v, isi_100 D (g v (st v)) := (differential_height_data_sum_le _ _).trans (sum_le_sum
        fun st _ => nonarchimedean_matrix_mul_bound.trans ((mul_le_of_le_one_left (matrix_norm_nonneg _ _)
          (integral_bound_le_one _)).trans (size_prod_le _ _)))
    _ = ∏ v, ∑ t, isi_100 D (g v t) := sum_pi_prod_eq_prod_sum fun v t => isi_100 D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ =>
        matrix_norm_nonneg _ _) fun v _ => by
        rw [sum_option_bool, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos (α := ℝ)) m]
    _ = 2 ^ (card U * (m + 2)) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem height_interval_estimate {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : MonomialParameters} (L : Y → DifferentialHeightData)
    (I : Y → U → Prop)
    (g : Y → U → finite_support_data → DifferentialHeightData) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i)
    (hL : ∀ y, LieSupportProjector 0 i (L y))
    (hn : ∑ y, isi_100 D (L y) ≤ 2 ^ c) (hg : ∀ y u, IndicatorDecomposition D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.AuxiliarySizeBounds h u σ) :
    congruent_at_prime (2 / 2 ^ s) (local_derivation_defect_le H i (∑ y, L y * ∏ u, algebraic_independent_of_adjoin_eq_top (I y u)))
      (local_derivation_defect_le H (i + 1) (∑ y, L y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u))) := by
  have h_loc_5536 : ∀ y, LieSupportProjector i (i + 1) (∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)) := fun y =>
    LieSupportProjector.pol_100 fun st _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928.mul (LieSupportProjector.witt_filtration_finset_prod fun u _ => (hg y u).f670928 _)
  have hP : ∀ e k, determinant_equation_bound H i (e + Finsupp.single i k) ↔ determinant_equation_bound H i e := determinant_bound_add_single le_rfl
  have eval_eq_sum_of_degree_cover : ∀ {ι : Type} (s : Finset ι) (f : ι → DifferentialHeightData), ev (∑ j ∈ s, f j) = ∑ j ∈ s, ev (f j) :=
    fun s f => differential_weight_sum s f
  have ex : ∀ b : Y → DifferentialHeightData, (∀ y, LieSupportProjector i (i + 1) (b y)) →
      local_derivation_defect_le H i (∑ y, L y * b y) = ∑ y, local_derivation_defect_le H i (L y) * ev (b y) := fun b hb => by
    simp only [local_derivation_defect_le, differential_weight_sum]; exact sum_congr rfl fun y _ => weight_mul_of_support hP (hb y)
  have hl : ∑ y, |local_derivation_defect_le H i (L y)| ≤ (2 : ℚ) ^ c := by
    exact_mod_cast (sum_le_sum fun y _ => abs_derivation_defect_le hi (hL y)).trans hn
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := finite_weight_expansion (s := s) p (fun y => local_derivation_defect_le H i (L y)) I (fun y u t => ev (g y u t)) hl
    (fun y => support_condition_of_le (derivation_defect_support hi (hL y)) (by omega))
    (fun y u => ⟨(hg y u).sum, (hg y u).small, (hg y u).pole, (hg y u).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hW : isi_100 D (∑ y, L y * ∑ st : U → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ u, g y u (st u)) ≤
      2 ^ (c + u * (p.m + 2)) := by
    calc _ ≤ ∑ y, isi_100 D (L y) * 2 ^ (u * (p.m + 2)) := (differential_height_data_sum_le _ _).trans (sum_le_sum
          fun y _ => nonarchimedean_matrix_mul_bound.trans (mul_le_mul_of_nonneg_left
            (sum_weighted_states_le _ (fun v t => (hg y v).norm t) hU) (matrix_norm_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  have ht := trunc (H := H) (s := s) (LieSupportProjector.pol_100 fun y _ => ((hL y).mono le_rfl (Nat.le_succ i)).mul
    ((h_loc_5536 y).mono (Nat.zero_le _) le_rfl)) hW (by omega)
  rw [ex _ fun y => LieSupportProjector.witt_filtration_finset_prod fun u _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928]
  rw [ex _ h_loc_5536] at ht
  simp only [eval_eq_sum_of_degree_cover, ev_mul_congr, eval_residual_proposition, coeff_prod_linear_apply] at ht ⊢
  exact (parabolic_lie_automorphism_exp_of_nilpotent_ad.trans ht).mono (le_of_eq (by ring))

lemma IndicatorDecomposition.prime_measure_scale_estimate (p : MonomialParameters) : IndicatorDecomposition D i p True fun s => algebraic_independent_of_adjoin_eq_top (s = none) :=
  ⟨fun _ => (is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _).f670928, by simp only [sum_option_bool, eval_residual_proposition]; simp,
    by rw [eval_residual_proposition]; simp, by rw [eval_residual_proposition]; simp [rational_weight_zero], by rw [eval_residual_proposition]; simp [rational_weight_zero],
    fun _ => (integral_bound_le_one _).trans (one_le_pow₀ one_le_two)⟩

lemma IndicatorDecomposition.mono {p p' : MonomialParameters} {I : Prop} {g : finite_support_data → DifferentialHeightData} (h : IndicatorDecomposition D i p I g) (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : IndicatorDecomposition D i p' I g :=
  ⟨h.f670928, h.sum, h.small.trans (by gcongr; norm_num), support_condition_of_le h.pole (by omega),
    support_condition_of_le h.div (by exact_mod_cast h3),
    fun s => (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)⟩

theorem rank_polynomial_matrix_le {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : determinant_product_equations → Prop)
    (T : X → Y → DifferentialHeightData)
    (hT : weighted_order_ideal n T) (he : ∀ x y, LieSupportProjector 0 i (T x y))
    (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, sum_nat_abs_coeff_le e ≤ d) :
    ((Matrix.of fun x y => differential_equation_weight P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, _, A, B, hM, hAB⟩ := hT
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := by
        exact_mod_cast rank_factorized_matrix_le (i := i) P T A B hAB fun x y e lie_bracket_eq_zero_of_ne =>
          ⟨fun j hj => (he x y e lie_bracket_eq_zero_of_ne j hj).2, hd x y e lie_bracket_eq_zero_of_ne⟩
    _ ≤ _ := by push_cast; gcongr

theorem card_le_rank_mul_log_aux {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, congruent_at_prime (1 / (16 * card X)) (algebraic_independent_of_adjoin_eq_top (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) :=
  card_le_rank_mul_log A hA hc

namespace weighted_order_ideal
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → DifferentialHeightData}
lemma mono (h : weighted_order_ideal n T) (e : n ≤ n') : weighted_order_ideal n' T :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1.trans e, h2⟩
lemma congr (h : weighted_order_ideal n T) (e : ∀ x y, T' x y = T x y) : weighted_order_ideal n T' :=
  let ⟨M, i, A, B, h1, h2⟩ := h; ⟨M, i, A, B, h1, fun x y => (e x y).trans (h2 x y)⟩
lemma comp (h : weighted_order_ideal n T) (f : X' → X) (g : Y' → Y) : weighted_order_ideal n fun x y => T (f x) (g y) :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, fun m x => A m (f x), fun m y => B m (g y), h1, fun _ _ => h2 _ _⟩
lemma swap (h : weighted_order_ideal n T) : weighted_order_ideal n fun y x => T x y :=
  let ⟨M, i, A, B, h1, h2⟩ := h
  ⟨M, i, B, A, h1, fun x y => (h2 y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩
lemma left (f : X → DifferentialHeightData) : weighted_order_ideal 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ x => f x, fun _ _ => 1, by simp, fun _ _ => by simp⟩
lemma right (f : Y → DifferentialHeightData) : weighted_order_ideal 1 fun (_ : X) y => f y :=
  ⟨Unit, inferInstance, fun _ _ => 1, fun _ y => f y, by simp, fun _ _ => by simp⟩
lemma triv [Fintype X] (T : X → Y → DifferentialHeightData) : weighted_order_ideal (card X) T :=
  ⟨X, inferInstance, fun m x => algebraic_independent_of_adjoin_eq_top (m = x), fun m y => T m y, le_rfl,
    fun x y => (sum_indicator_eq_mul x fun m => T m y).symm⟩
lemma mul (h : weighted_order_ideal n T) (h' : weighted_order_ideal n' T') : weighted_order_ideal (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, _, A, B, h1, h2⟩ := h
  obtain ⟨M', _, A', B', h_loc_21736, h2'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y,
    ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul h1 h_loc_21736 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · beta_reduce; rw [h2, h2', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
lemma valuation_monomial_lt_comparison [Fintype J] {T : J → X → Y → DifferentialHeightData} (h : ∀ j, weighted_order_ideal n (T j)) :
    weighted_order_ideal (card J * n) fun x y => ∑ j, T j x y := by
  choose M hM A B h1 h2 using h
  refine ⟨Σ j, M j, inferInstance, fun q x => A q.1 q.2 x, fun q y => B q.1 q.2 y, ?_,
    fun x y => by beta_reduce; rw [Fintype.sum_sigma]; exact sum_congr rfl fun j _ => h2 j x y⟩
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact (sum_le_sum fun j _ => h1 j).trans (by simp)
lemma pol_100 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → DifferentialHeightData} (h : weighted_order_ideal n T) :
    weighted_order_ideal n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, i, A, B, h1, h2⟩ := h
  refine ⟨M, i, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), h1, fun x y => ?_⟩
  simp only [h2, sum_mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
end weighted_order_ideal

open W (F)
def CutOutInWeight_1 {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → DifferentialHeightData) : Prop :=
  weighted_order_ideal (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace CutOutInWeight_1
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → DifferentialHeightData}
lemma mono (h : CutOutInWeight_1 sd b T) (e : b ≤ b') : CutOutInWeight_1 sd b' T :=
  weighted_order_ideal.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : CutOutInWeight_1 sd b T) (e : ∀ x, T' x = T x) : CutOutInWeight_1 sd b T' :=
  weighted_order_ideal.congr h fun _ _ => e _
lemma exists_bounded_local_ideal_expansion : CutOutInWeight_1 sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun e _ => e.elim, fun e _ => e.elim, by simp; positivity,
    fun _ _ => by simp⟩
lemma fg_adjoin_and_is_transcendence_basis {h_loc_505 : Λ' → Bool} (h : CutOutInWeight_1 sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_loc_505 j = sd i → x j = y j) → g x i = g y i) :
    CutOutInWeight_1 h_loc_505 b fun x => T (g x) :=
  (weighted_order_ideal.comp h g g).congr fun x y => congrArg T <| funext fun i => by
    cases hs : sd i <;> exact hg i _ _ fun j hj => by simp [hj, hs]
lemma exists_polynomial_lift_with_support {h_loc_505 : Λ' → Bool} (h : CutOutInWeight_1 sd b T) (r : Λ → Λ') (e : ∀ i, h_loc_505 (r i) = sd i) :
    CutOutInWeight_1 h_loc_505 b fun x => T fun i => x (r i) :=
  h.fg_adjoin_and_is_transcendence_basis (fun x i => x (r i)) fun i _ _ hxy => hxy _ (e i)
lemma exists_column_choice_for_det_product (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : CutOutInWeight_1 sd 0 T := by
  unfold CutOutInWeight_1; rw [Real.rpow_zero]
  cases p
  · exact (weighted_order_ideal.left fun x => T x).congr fun x y => h _ _ fun j hj => by simp [hj]
  · exact (weighted_order_ideal.right fun y => T y).congr fun x y => h _ _ fun j hj => by simp [hj]
lemma mul (h : CutOutInWeight_1 sd b T) (h' : CutOutInWeight_1 sd b' T') : CutOutInWeight_1 sd (b + b') fun x => T x * T' x := by
  unfold CutOutInWeight_1; rw [Real.rpow_add two_pos]; exact weighted_order_ideal.mul h h'
lemma witt_filtration_finset_prod [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → DifferentialHeightData} (h : ∀ j, CutOutInWeight_1 sd (b j) (T j)) :
    CutOutInWeight_1 sd (∑ j, b j) fun x => ∏ j, T j x := by
  refine Finset.induction_on (univ : Finset J) ?_ fun a s ha ih => ?_
  · simpa using exists_column_choice_for_det_product (sd := sd) (T := fun _ => 1) true fun _ _ _ => rfl
  · simpa [sum_insert ha, prod_insert ha] using (h a).mul ih
lemma pol_100 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → DifferentialHeightData} (p : Λ' → Bool) (h : CutOutInWeight_1 (Sum.elim sd p) b T) :
    CutOutInWeight_1 sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := Equiv.piEquivPiSubtypeProd (p · = true) fun _ => F
  refine (weighted_order_ideal.pol_100 (weighted_order_ideal.comp h
    (fun q : (Λ → F) × ({k // ¬ p k} → F) => Sum.elim q.1 fun k => e.symm (0, q.2) k)
    (fun q : (Λ → F) × ({k // p k} → F) => Sum.elim q.1 fun k => e.symm (q.2, 0) k))).congr
    fun x y => ?_
  beta_reduce
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext fun j => ?_)
  rcases j with l | k
  · simp only [Sum.elim_inl]; cases sd l <;> rfl
  · cases hk : p k <;> simp [e, hk]
lemma transfer_coordinates (i j : Λ) : CutOutInWeight_1 sd (if sd i = sd j then 0 else 1) fun x => algebraic_independent_of_adjoin_eq_top (x i = x j) := by
  split_ifs with hs
  · exact exists_column_choice_for_det_product (sd i) fun x y hxy => by rw [hxy i rfl, hxy j hs.symm]
  have w : weighted_order_ideal (2 ^ (1 : ℝ)) fun a b : F => (algebraic_independent_of_adjoin_eq_top (a = b) : DifferentialHeightData) := (weighted_order_ideal.triv _).mono (by simp)
  cases hi : sd i <;> cases hj : sd j <;> simp [hi, hj] at hs
  · exact (w.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, cond_true, cond_false]
  · exact (w.comp (· j) (· i)).congr fun x y => by
      simp only [hi, hj, cond_true, cond_false]; exact indicator_congr eq_comm
lemma valuation_monomial_lt_comparison [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → DifferentialHeightData}
    (h : ∀ j, CutOutInWeight_1 sd b (T j)) : CutOutInWeight_1 sd (b + n) fun x => ∑ j, T j x := by
  unfold CutOutInWeight_1 at h ⊢
  refine (weighted_order_ideal.valuation_monomial_lt_comparison h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  gcongr
  exact_mod_cast hn
end CutOutInWeight_1

end
end Ari_102.PolynomialEliminationData
