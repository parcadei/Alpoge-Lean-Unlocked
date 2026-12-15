module
public import P.FiniteSetLogBound_M32997

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.Moc_101
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open Fintype (card)

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded_1 e H) :
    Bounded_1 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, effective_form_bound_mono h hb, hz⟩

private theorem le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem iterate_le_size_add_mul {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (le_prime_power_window hG) hij b

private theorem pol_103 {G G' : ℕ → ℕ} (hL : Lift G G') {g d : ℕ} (con_105 : d ≤ g) :
    (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_mem_251 : G g ≤ A := le_prime_power_window hG _
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_mem_251
  have hd : d ≤ A := by
    have : g ≤ (g + 2) ^ (g + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
    exact le_trans con_105 (this.trans (hg2.trans h_mem_251))
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have height_bound_prod : (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := height_bound_prod
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := iterate_le_size_add_mul hG (by norm_num) g
    _ ≤ G' g := hG' g

private theorem log_abs_discr_nonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact Real.log_nonneg h

theorem algebraic_coordinate_condition_holds : algebraic_coordinate_condition_2 := by
  intro hle G G' hL hq even_theta_relations_of_arithmetic_data h_loc_21909 g σ ν _ _ _ _ ρ hcard hρ F _ _ exists_weighted_homogeneous_monic_relation x v htan
  have hGG' : G g ≤ G' g := (iterate_le_size_add_mul hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  have hD := log_abs_discr_nonneg_2 F
  set d := finrank ℚ F with hd
  have has_matrix_derivative_at_ratio : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have h_loc_544 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases h_loc_15676 : (G g : ℝ) ≤ S
  · by_cases wed_100 : ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, coordinate_minor x v (a w) ≠ 0) ∧ (∀ w, coordinate_minor x v (b w) ≠ 0) ∧
        (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b
    · obtain ⟨a, b, ha, hb, hlt⟩ := wed_100
      exact .inl (exceptional_mono_1 hGG' (h_loc_21909 g σ ν ρ hcard hρ F exists_weighted_homogeneous_monic_relation x v a b htan h_loc_15676 ha hb hlt))
    · right
      intro a b ha hb
      have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b) := fun h => wed_100 ⟨a, b, ha, hb, h⟩
      push Not at hnot
      have : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith
  · right
    intro a b _ _
    push Not at h_loc_15676
    have hquot := (even_theta_relations_of_arithmetic_data g σ ν F ρ x v hcard hρ htan).2.2
    have blo_104 : ∀ I : σ → σ ⊕ ν, logHeight₁ (coordinate_minor x v I) ≤ d * (G (G g) * (1 + S)) := by
      intro I
      have h := hq (G g) F (σ ⊕ ν) x (coordinate_minor x v I) (hquot I)
      have : logHeight₁ (coordinate_minor x v I) = d * ht (coordinate_minor x v I) := by
        simp only [ht, ← hd]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h has_matrix_derivative_at_ratio.le
    have pairing_sub_left := hle F (σ → σ ⊕ ν) σ (coordinate_minor x v) (fun I s => x (I s)) a b
    have h_loc_9729 : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
      rw [Fintype.card_fun]
      have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
      have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
      exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
    have hc := pol_103 hL exists_weighted_homogeneous_monic_relation
    calc adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b
        ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (coordinate_minor x v I) := pairing_sub_left
      _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => blo_104 I
      _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (1 + G g))) := by
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) has_matrix_derivative_at_ratio.le
        gcongr
      _ = (((g + 1) ^ g * d * G (G g) * (1 + G g) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hc
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + G' g := by linarith

end w_arith.V.EffectiveHeightBounds.Moc_101
