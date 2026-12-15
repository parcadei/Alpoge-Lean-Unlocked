import P.UniformArithmeticBounds_M71333

noncomputable section
namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)
open w_arith.RelativeForm_1 (EtaleSolution augmented_coordinate_pair_condition height_1)
variable {F : Type} [Field F]

private theorem effective_form_bound_mono {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem polynomial_size_bounds_mono_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : PointedFieldExtension σ r} {g g' : ℕ}
    (h : 𝓛.Pol_100 g) (hg : g ≤ g') : 𝓛.Pol_100 g' :=
  ⟨h.1.trans hg, fun i => effective_form_bound_mono (h.2.1 i) hg, fun i => effective_form_bound_mono (h.2.2 i) hg⟩

private theorem le_majorant_of_le_pow_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem lie_word_height_nonneg [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ height_1 c₀ := by
  unfold height_1
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem total_degree_specialize_rename_le {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem power_le_of_exponential_bound {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem number_field_polynomial_estimate_19 : faltings_coset_bound_of_polynomial_bounds := by
  intro local_log_height a G hG hNF hle_120 h_loc_4797 F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha h_loc_7044 h_loc_14065 hH h_loc_4271 hη hQ
  have hle := le_majorant_of_le_pow_1 hG
  have ten_101 : (card σ + r + 1) ^ (card σ + 1) ≤ a := power_le_of_exponential_bound hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans ten_101)
  have h_loc_19600 := lie_word_height_nonneg c₀
  have e₀ : 1 ≤ logarithmic_field_height F := (local_log_height F).1 ▸ ((local_log_height F).2 1).1
  have e₁ : logarithmic_field_height F ≤ η := (local_log_height F).1 ▸ (((local_log_height F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have h_ne_zero_173 : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have lift_compatibility_1 : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A ten_101 (fun i => (hρ i).imp fun f hf => hf.1) h_loc_7044 h_loc_14065 with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨h_loc_4366, c', A', hS', h_loc_8503, hs', hh', h_loc_17569⟩ :=
      h_loc_4797 F σ r (G g) 𝓛 c₀ x V A _ hcard (polynomial_size_bounds_mono_2 h_loc_7044 (hle g)) h_loc_14065 hR
    refine Or.inr ⟨h_loc_4366, c', A', polynomial_size_bounds_mono_2 hS' lift_compatibility_1, h_loc_8503, hs', h_loc_17569, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have exists_weighted_homogeneous_monic_relation : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (total_degree_specialize_rename_le _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := hle_120 F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK exists_weighted_homogeneous_monic_relation hy hl ha (polynomial_size_bounds_mono_2 h_loc_7044 (hle g)) h_loc_14065 hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum h_loc_4271
    obtain ⟨h_loc_4366, c', A', hS', h_loc_8503, hs', hh', h_loc_17569⟩ :=
      h_loc_4797 F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (polynomial_size_bounds_mono_2 h_loc_7044 ((hle g).trans (hle _))) h_loc_14065 hR
    refine Or.inr ⟨h_loc_4366, c', A', hS', h_loc_8503, hs', h_loc_17569, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end w_arith.FieldPointFunctor
