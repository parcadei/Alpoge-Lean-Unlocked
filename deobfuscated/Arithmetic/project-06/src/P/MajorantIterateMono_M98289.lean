import P.BihomogeneousComplexityBounds_M40798
import P.MemBinaryPadicWeightFiltrationOfLe_M20122

noncomputable section
namespace w_arith.RelativeForm_1
open Ari_102 NumberField Module AbcStatement_1 Height w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData w_arith.V.CoprimeSumHypotheses
open w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)
open Fintype (card)

private theorem sixth_power_le_majorant {a : ℕ} {G : ℕ → ℕ} (h : is_monotone_majorant a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold power_growth_bound
  have h_lt_382 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h_lt_382

private theorem add_le_majorant {a : ℕ} {G : ℕ → ℕ} (h : is_monotone_majorant a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem maj_100 {a : ℕ} {G : ℕ → ℕ} (h : is_monotone_majorant a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (add_le_majorant h _))

private theorem multiplicative_inverse_bound {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (bounded_field_representation_one : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, bounded_field_representation_one]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem le_mul_of_reciprocal_bound {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (blo_104 : Y * z ≤ J) : z ≤ ρ * J := by
  have h_lt_505 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY h_lt_505) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left blo_104 h_lt_505

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_sub_le_1 {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement_1.ht (x - y) ≤ Real.log 2 + AbcStatement_1.ht x + AbcStatement_1.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcStatement_1.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem arithmetic_polynomial_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ProjectiveImageCriterion γ s Φ B} {g g₁ : ℕ} (h : projective_coset_condition g 𝓜) (hg : g ≤ g₁) : projective_coset_condition g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded_1 g P → Bounded_1 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, height_polynomial_bound g q → height_polynomial_bound g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem genus_condition_mono {γ ι ζ φ : Type} {𝒜 : w_arith.V.SeparatingFormFamily γ ι ζ φ} {g g₁ : ℕ}
    (h : invariant_family_polynomial_bounds g 𝒜) (hg : g ≤ g₁) : invariant_family_polynomial_bounds g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded_1 g P → Bounded_1 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, height_polynomial_bound g q → height_polynomial_bound g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem laurent_polynomial_size_bounds_mono {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : LaurentExponentData Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.Pol_100 g) (hg : g ≤ g₁) : 𝒞.Pol_100 g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem relative_form_arithmetic_polynomial_condition : w_arith.RelativeForm_1.arithmetic_polynomial_condition_2 := by
  intro local_log_height sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ blo_104 h_loc_7048 hI exists_ad_nilpotent_eigenvector_of_row_pairings wed_100 hu hinf hfin horder
  have h_le_3110 := step.1
  set d := finrank ℚ F with h_arg_11332
  obtain ⟨D, h_le_4780, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with h_arg_11181
  obtain ⟨h_le_5845, -⟩ := hvalid.2.2
  have h_loc_16043 := hsize.1
  set N := G g with hN
  have h_loc_11898 : g ≤ N := (by omega : g ≤ a + g + 2).trans (add_le_majorant h_le_3110 g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (add_le_majorant h_le_3110 g)
  have h_le_5182 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_le_3292 : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [h_arg_11181]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := sixth_power_le_majorant h_le_3110 N
    omega
  set M := G (G N) with hM
  have h_le_4422 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (add_le_majorant h_le_3110 _)
  set E := G (g + b) with hE
  have h_le_7173 : E ≤ M := h_le_3110.1 (by omega)
  have h_loc_2252 : g < E := (by omega : g < a + (g + b) + 2).trans_le (add_le_majorant h_le_3110 _)
  set g' := G M with hg'
  have h_le_4680 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (add_le_majorant h_le_3110 _)
  have h_loc_565 := sixth_power_le_majorant h_le_3110 M
  have h_loc_10984 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_le_6829 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have log_height_le_of_size_bound : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have h_le_413 : G g' ≤ G' g := by
    have h_loc_15699 := maj_100 h_le_3110 (by norm_num : 5 ≤ 9) g
    exact h_loc_15699.trans (step.2 g)
  have h_le_4777 : E ≤ G' g := by
    have h_loc_18377 : G^[3] g ≤ G^[9] g := maj_100 h_le_3110 (by norm_num) g
    exact h_le_7173.trans (h_loc_18377.trans (step.2 g))
  obtain ⟨𝒜, hcov, h_mem_1411, h_arg_2691, h_mem_1423⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (arithmetic_polynomial_mono hvalid.2.2 (by omega)) (laurent_polynomial_size_bounds_mono hsize (by omega)) (by omega)
  have hcov' : invariant_family_polynomial_bounds g' 𝒜 := genus_condition_mono hcov ((h_le_3110.1 hg₁).trans (by omega))
  have h_loc_4245 : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', graded_configuration_bound I c' → witt_family_condition 𝒜 p n E E c' :=
    fun p _ hp c' hc' => h_arg_2691 p n E c' (hD b p hp c' hc' (hgen p (h_loc_2252.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with h_arg_4861
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [h_arg_4861]; exact_mod_cast this
  have h_loc_3705 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, h_loc_21646⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (h_mem_1411 I hvalid.1) h_loc_4245 log_height_le_of_size_bound hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ h_loc_3705.ne').symm)
  obtain ⟨-, hinv, scaled_root_bound, -, -⟩ := hvalid.1 F c t ϑ v hI exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have theta_pos_1 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI exists_ad_nilpotent_eigenvector_of_row_pairings.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.1 exists_ad_nilpotent_eigenvector_of_row_pairings.2.2).1
  have height_cons_one_le_sum : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_loc_4475 : ∀ f, 𝒞.local_exponent_sum_sub_correction v u f ≠ 0 := fun f => mul_ne_zero (height_cons_one_le_sum _) (Units.ne_zero _)
  obtain ⟨hD0, h_ne_zero_699, hz, hβ⟩ := h_mem_1423 F c t ϑ v u exists_ad_nilpotent_eigenvector_of_row_pairings
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, h_le_3117⟩ := local_log_height F
  have coefficient_norm_4 : 1 ≤ number_field_bound (G' g) F := (h_le_3117 (G' g)).1
  have h_le_7996 : number_field_bound (G g') F ≤ number_field_bound (G' g) F := (h_le_3117 (G g')).2.2 _ h_le_413
  have h_le_3344 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have h_le_6454 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ h_le_3344
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le h_le_6454 coefficient_norm_4
    linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h_loc_24386 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ h_le_3344 h_le_413
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by rw [h_arg_11332]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_loc_14347 : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [h_arg_4861]; linarith) h_loc_16021
  have h_le_2649 : 1 * (d : ℝ) * J ≤
      place_selection_height (fun f => eval_polynomial_mv_polynomial c x ϑ (𝒜.β f) / eval_nested_mv_polynomial c x 𝒜.D) a' b' := by
    have h_loc_24996 : (fun f => eval_polynomial_mv_polynomial c x ϑ (𝒜.β f) / eval_nested_mv_polynomial c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.local_exponent_sum_sub_correction v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [h_loc_24996, ArithmeticReduction.place_height_pow_mul (fun f : ψ × Φ => 𝒞.local_exponent_sum_sub_correction v u f.1) (fun f => v f.2)
      (fun f => h_loc_4475 _) (fun f => height_cons_one_le_sum _) b D a' b']
    have hS : place_selection_height (fun f : ψ × Φ => 𝒞.local_exponent_sum_sub_correction v u f.1) a' b' = place_selection_height (𝒞.local_exponent_sum_sub_correction v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ place_selection_height (fun f : ψ × Φ => v f.2) a' b' := by
      have := ArithmeticReduction.sum_weighted_log_places sizes v height_cons_one_le_sum y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := wed_100 f
        rw [AbcStatement_1.ht, ← h_arg_11332, div_le_iff₀ has_matrix_derivative_at_ratio] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have h_mem_1178 : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [h_arg_11181]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * place_selection_height (𝒞.local_exponent_sum_sub_correction v u) f₀ f₁ := by
      rw [h_mem_1178]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * place_selection_height (𝒞.local_exponent_sum_sub_correction v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * place_selection_height (𝒞.local_exponent_sum_sub_correction v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * place_selection_height (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : number_field_bound (G g') F ≤ ρ * J :=
    le_mul_of_reciprocal_bound h_loc_24386 hXY hρ (by linarith [(h_le_3117 (G g')).1])
      ((mul_le_mul_of_nonneg_left h_le_7996 (by positivity)).trans blo_104)
  have h_le_4880 : ∀ j, AbcStatement_1.ht (c j) ≤ ρ * J :=
    fun j => le_mul_of_reciprocal_bound h_loc_24386 hXY hρ (ht_nonneg_of_number_field _) (h_loc_7048 j)
  have hxC : ∀ l, AbcStatement_1.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcStatement_1.ht (t i) ≤ C * J
      rw [← scaled_root_bound i]
      exact (wed_100 _).trans h_loc_14347
    · exact (hu j).trans h_loc_14347
  have h_le_4757 : AbcStatement_1.ht ϑ ≤ C * J := by
    rw [← theta_pos_1]
    have h1 := height_sub_le_1 (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := wed_100 a₁
    have h4 := wed_100 a₂
    rw [h_arg_4861]
    linarith
  have h_ne_zero_1056 : ∀ f, eval_polynomial_mv_polynomial c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_loc_4475 f.1)) (pow_ne_zero _ (height_cons_one_le_sum f.2)) h1.symm
  have h_loc_13710 : ∀ (w : FinitePlace F) i, w (eval_polynomial_mv_polynomial c x ϑ (𝒜.z (b' w) i) / eval_nested_mv_polynomial c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact multiplicative_inverse_bound (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have h_loc_22637 :
      ∀ (w : InfinitePlace F) i, w (eval_polynomial_mv_polynomial c x ϑ (𝒜.z (a' w) i) / eval_nested_mv_polynomial c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact multiplicative_inverse_bound (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, h_ne_zero_173, exists_weighted_homogeneous_monic_relation, h_loc_16179, exi_115⟩ :=
    h_loc_21646 F J c x ϑ a' b' hdisc hI h_le_4880 hxC h_le_4757 hD0 h_ne_zero_699 h_ne_zero_1056 h_loc_13710 h_loc_22637 h_le_2649
  exact ⟨H, h_ne_zero_173, exists_weighted_homogeneous_monic_relation.trans h_le_4777, fun α => (h_loc_16179 α).trans_eq (inv_mul_eq_div _ _), exi_115⟩

end w_arith.RelativeForm_1
