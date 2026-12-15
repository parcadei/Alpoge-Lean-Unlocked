module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M76933

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def weighted_law_comparison (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, rational_family_comparison H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
  {H H' θ acc acc' J J' : ℝ}

theorem weighted_law_comparison.mono (h : weighted_law_comparison θ acc J H S T) (ha : acc ≤ acc') (blo_104 : J ≤ J') (hH : H ≤ H') :
    weighted_law_comparison θ acc' J' H' S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι.trans blo_104, fun i => ⟨(hR i).1.mono hH, fun x => ((hR i).2 x).trans hH⟩,
    fun x => (hx x).trans ha⟩

theorem weighted_law_comparison.right (h : weighted_law_comparison θ acc J H S T) (h' : rational_family_comparison H' T U) :
    weighted_law_comparison θ acc J (H * H') S U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι, fun i => ⟨(hR i).1.trans h', fun x => ((hR i).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR i).1.one_le_log_norm_discr_sum) h'.one_le_log_norm_discr_sum)⟩, hx⟩

theorem rational_family_comparison.weighted_law_of_approximation (h : rational_family_comparison H S T) (hS : ∀ x, |(S x : ℝ)| ≤ H) (θ : ℝ) :
    weighted_law_comparison θ 0 1 H S T :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => θ, 0, by simp, fun _ => ⟨h, hS⟩, fun x => by simp⟩

theorem weighted_law_comparison.is_homogeneous_bind_bihomogeneous {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ}
    {W : (∀ v, X v) → ℤ} (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc)
    (h' : ∀ k, weighted_law_comparison (c k) acc' J H (S' k) T) :
    weighted_law_comparison θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι _ R d Z hι hR hx using h'
  refine ⟨Σ k, ι k, inferInstance, fun p => R p.1 p.2, fun p => d p.1 p.2,
    fun x => W x + ∑ k, Z k x, ?_, fun p => hR p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_sum fun k (_ : k ∈ univ) => hι k
  · convert (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k (_ : k ∈ univ) => hx k x))) using 2
    · simp only [Fintype.sum_sigma, sum_sub_distrib]
      push_cast
      ring
    · simp

@[simp, norm_cast] theorem sign_rational_cast_real (s : SignType) : ((s : ℚ) : ℝ) = s := by
  cases s <;> simp

theorem abs_prod_sign_le_one (s : V → SignType) : |∏ v, (s v : ℝ)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by rcases s v with _ | _ | _ <;> simp

theorem signed_transform_cast_eq_sum (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (signed_transform_bound A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [signed_transform_bound, map_sum_bilinear_columns]

theorem signed_transform_tensor_comparison (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    tensor_comparison (signed_transform_bound A T) T :=
  ⟨fun v a b => A v a b, fun x => by simp only [signed_transform_bound, SignType.intCast_cast]⟩

theorem abs_sign_transform_le_sum_abs (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_prod_sign_le_one _)

theorem abs_signed_transform_le_sum (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |(signed_transform_bound A T x : ℝ)| ≤ ∑ y, |(T y : ℝ)| := by
  rw [signed_transform_cast_eq_sum]
  exact abs_sign_transform_le_sum_abs A _ x

theorem finite_assignment_approximation.weighted_law_of_approximation {J : ℕ} (h : finite_assignment_approximation θ acc J S T) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : weighted_law_comparison θ acc J H S T := by
  obtain ⟨A, e, W, hx⟩ := h
  exact ⟨Fin J, inferInstance, fun j => signed_transform_bound (A j) T, fun j => (2 ^ e j)⁻¹, W, by simp,
    fun j => ⟨(signed_transform_tensor_comparison _ _).rational_comparison_of_tensor hH, fun x => (abs_signed_transform_le_sum _ _ x).trans hT⟩,
    fun x => by simpa only [div_eq_inv_mul] using hx x⟩

theorem weighted_law_comparison.signed_transform_bound {N : ℝ} (h : weighted_law_comparison θ acc J H T U) (A : ∀ v, X v → Y v → SignType)
    (hN : 1 ≤ N) (hc : (Fintype.card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    weighted_law_comparison θ (N * acc) J (N * H) (signed_transform_bound A T) U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have key : ∀ (f : (∀ v, Y v) → ℝ) (b : ℝ), 0 ≤ b → (∀ y, |f y| ≤ b) → ∀ x : ∀ v, X v,
      |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ N * b := fun f b hb hf x =>
    (abs_sign_transform_le_sum_abs A f x).trans <| (sum_le_sum fun y _ => hf y).trans <| by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hb
  have hH i : 0 ≤ H := zero_le_one.trans (hR i).1.one_le_log_norm_discr_sum
  refine ⟨ι, _, fun i => Ari_102.signed_transform_bound A (R i), c,
    fun x => ∑ y, (∏ v, (A v (x v) (y v) : ℤ)) * W y, hι, fun i => ⟨((signed_transform_tensor_comparison A _).functional_comparison_trans
      (hR i).1).mono (le_mul_of_one_le_left (hH i) hN), fun x => ?_⟩, fun x => ?_⟩
  · rw [signed_transform_cast_eq_sum]
    exact key _ _ (hH i) (hR i).2 x
  · convert key _ _ ha hx x using 2
    simp only [signed_transform_cast_eq_sum, mul_sum]
    rw [sum_comm]
    push_cast [SignType.intCast_cast]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, mul_sub, mul_sum]
    ring_nf

theorem weighted_law_comparison.fg_adjoin_and_is_transcendence_basis {X' : V → Type} [∀ v, Fintype (X' v)] {S' : (∀ v, X' v) → ℚ}
    (h : weighted_law_comparison θ acc J H S' T) (a : ∀ v, X v → SignType) (g : ∀ v, X v → X' v)
    (hS : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * S' fun v => g v (x v)) : weighted_law_comparison θ acc J H S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have hp (x : ∀ v, X v) : |∏ v, (a v (x v) : ℝ)| ≤ 1 := abs_prod_sign_le_one _
  refine ⟨ι, _, fun i x => (∏ v, (a v (x v) : ℚ)) * R i fun v => g v (x v), c,
    fun x => (∏ v, (a v (x v) : ℤ)) * W fun v => g v (x v), hι, fun i => ⟨(tensor_comparison.fg_adjoin_and_is_transcendence_basis
      (fun v y => a v y) g fun x => by simp [SignType.intCast_cast]).functional_comparison_trans (hR i).1,
      fun x => ?_⟩, fun x => ?_⟩
  · push_cast [sign_rational_cast_real]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans ((hR i).2 _)
  · convert mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans (hx fun v => g v (x v)) using 1
    rw [hS, ← abs_mul]
    push_cast [SignType.intCast_cast, sign_rational_cast_real]
    simp only [mul_sub, mul_sum]
    ring_nf

end Ari_102
