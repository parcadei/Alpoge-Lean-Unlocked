import P.InvariantFamilyPolynomialBounds_M10859
import P.Jump_M80674
import P.HeightMulLe_M06796
import P.MemBinaryPadicWeightFiltrationOfLe_M92991

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
  w_arith.V.is_adapted_family
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

namespace polynomial_lift_condition

theorem weight_filtration_mono_nat {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ}
    (h : k ≤ k') :
    weight_filtration_1 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_filtration_1 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_iff_support_weight_le.2 fun b hb => (mem_iff_support_weight_le.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem witt_associated_submodule_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (h : k ≤ k') : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_filtration_mono_nat h))

theorem witt_polynomial_comparison {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k)
    (hk : k ≤ k') :
    weighted_witt_fraction_bound p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_173, h_le_5420, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_filtration_mono_nat hk), h2, fun Q hQ => ?_, H, h_ne_zero_173, h_le_5420,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_associated_submodule_mono _ hk) _) (weight_filtration_mono_nat hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_filtration_mono_nat hk hB, SetLike.le_def.1
      (mul_le_mul' (witt_associated_submodule_mono _ hk) (weight_filtration_mono_nat hk)) hB'⟩

theorem effective_form_bound_mono {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end polynomial_lift_condition

end w_arith.V.EffectiveForm_1.FiniteIndexData

end

end

noncomputable section
namespace w_arith.V.EffectiveForm_1.FiniteIndexData
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField Module AbcStatement_1 w_arith.exists_symplectic_action_with_shift.cartier_image_condition
  w_arith.V.is_adapted_family Height
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)
open Fintype (card)

namespace polynomial_specialization_condition_4

def polynomial_complexity_bound_3 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem genus_condition_mono {γ ι ζ φ : Type} {𝒜 : SeparatingFormFamily γ ι ζ φ} {g g' : ℕ} (h : invariant_family_polynomial_bounds g 𝒜)
    (hg : g ≤ g') :
    invariant_family_polynomial_bounds g' 𝒜 :=
  ⟨effective_form_bound_mono h.1 hg, ⟨h.2.1.1.trans hg, fun k => effective_form_bound_mono (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => effective_form_bound_mono ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => effective_form_bound_mono ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem height_pow_le (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, analytic_image_condition_3.height_singleton_le, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := analytic_image_condition_3.height_mul_le_2 (x ^ i) x
    push_cast
    linarith

theorem height_sum_range_le (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, analytic_image_condition_3.height_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := analytic_image_condition_3.ht_add_le (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem height_eval_nested_le {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded_1 g P) (c : γ → F) (t : ι → F) {L : ℝ}
    (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (eval_nested_mv_polynomial c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : Quo_100 g (Sum.elim c t) (eval_nested_mv_polynomial c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (eval_nested_mv_polynomial c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hne_106

theorem height_eval_nested_polynomial_le {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : height_polynomial_bound g P) (c : γ → F) (t : ι → F)
    (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (theta_pos_1 : ht ϑ ≤ L) :
    ht (eval_polynomial_mv_polynomial c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have exh_100 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.eval₂_eq_sum_range]
  have h_loc_5629 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (eval_nested_mv_polynomial c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := analytic_image_condition_3.height_mul_le_2 (eval_nested_mv_polynomial c t (P.coeff i)) (ϑ ^ i)
    have h2 := height_pow_le ϑ i
    have h3 := height_eval_nested_le hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcStatement_1.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have exists_weighted_homogeneous_monic_relation : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), eval_nested_mv_polynomial c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (eval_nested_mv_polynomial c t (P.coeff i) * ϑ ^ i)) :=
        height_sum_range_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum h_loc_5629
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right exists_weighted_homogeneous_monic_relation hB0

theorem effective_coset_polynomial_bound_1 {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : height_polynomial_bound g P)
    (hD : Bounded_1 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (blo_104 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J)
    (theta_pos_1 : ht ϑ ≤ (g + 1) * J) :
    ht (eval_polynomial_mv_polynomial c t ϑ P / eval_nested_mv_polynomial c t D) ≤ polynomial_complexity_bound_3 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hne_106 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := height_eval_nested_polynomial_le hQ hP c t ϑ hL hc ht' theta_pos_1
  have h2 := height_eval_nested_le hQ hD c t hc ht'
  have h3 := analytic_image_condition_3.height_div_le_2 (eval_polynomial_mv_polynomial c t ϑ P) (eval_nested_mv_polynomial c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) :=
        mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hne_106
    linarith
  have abv_100 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left abv_100 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold polynomial_complexity_bound_3
  push_cast
  nlinarith

end Height

end polynomial_specialization_condition_4

end w_arith.V.EffectiveForm_1.FiniteIndexData

end
