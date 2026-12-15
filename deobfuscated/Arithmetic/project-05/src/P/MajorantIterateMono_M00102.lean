module
public import P.DifferentialExpression_M29544
public import P.HomogeneousSystemTrivialZeroBound_M61782
public import P.ExistsSpanCoefficientsOfPowMem_M34264

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace subfield_growth_condition_1

section Bounds
variable {G G' : ℕ → ℕ}

private theorem lt_prime_power_window (hG : Num_100 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem maj_100 (hG : Num_100 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_prime_power_window hG _).le

private theorem add_le_iterate_succ_of_le_iterate_2 (hG : Num_100 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := lt_prime_power_window hG (G^[n] b)
    omega

private theorem iterate_le_majorant (blo_104 : theta_locus_at 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    maj_100 blo_104.1 g (by have := add_le_iterate_succ_of_le_iterate_2 blo_104.1 g 99; omega)
  have h3 : jump_1 G g ≤ G' g := by simpa using blo_104.2 g
  exact h2.trans h3

private theorem pow_le_of_prime_power_window (hG : Num_100 G) {x e : ℕ} (he : e ≤ x + 2) : x ^ e ≤ G x :=
  calc x ^ e ≤ (x + 2) ^ e := Nat.pow_le_pow_left (by omega) _
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G x := hG.2 x

theorem exists_iterated_exponential_bound (hG : Num_100 G) {g n k m N : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hm : m ≤ g)
    (hN : N ≤ (n * m + 1) ^ n) :
    N + m ≤ G^[4] g ∧ (k * (N + m + 1) ^ n + 1) ^ 3 ≤ G^[4] g := by
  have finite_prime_condition_of_max_valuation_diff : G^[4] g = G (G (G (G g))) := rfl
  rw [finite_prime_condition_of_max_valuation_diff]
  set t := G g with ht
  set T := G t with hT
  set V := G T with hV
  have hgt : g + 2 ≤ t := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have htT : t < T := lt_prime_power_window hG t
  have h_loc_11000 : T < V := lt_prime_power_window hG T
  have hVW : V < G V := lt_prime_power_window hG V
  have ha : n * m + 1 ≤ t := by
    have h1 : n * m ≤ g * g := Nat.mul_le_mul hn hm
    have h2 : g * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h_loc_18819 : N ≤ t ^ t :=
    hN.trans ((Nat.pow_le_pow_left ha n).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hb : N + m + 1 ≤ T := by
    have h1 : t ^ t ≤ (t + 2) ^ t := Nat.pow_le_pow_left (by omega) _
    have h2 : (t + 2) ^ (t + 2) = (t + 2) ^ t * (t + 2) ^ 2 := pow_add _ _ _
    have h3 : 1 ≤ (t + 2) ^ t := Nat.one_le_pow _ _ (by omega)
    have h4 := hG.2 t
    have h5 : (t + 2) ^ t + t + 1 ≤ (t + 2) ^ t * (t + 2) ^ 2 := by
      have hQ : t + 4 ≤ (t + 2) ^ 2 := by nlinarith
      have abv_100 := Nat.mul_le_mul_left ((t + 2) ^ t) hQ
      have h7 : t ≤ (t + 2) ^ t * t := Nat.le_mul_of_pos_left t h3
      have h_loc_9582 : (t + 2) ^ t * (t + 4) = (t + 2) ^ t * t + 4 * (t + 2) ^ t := by ring
      omega
    omega
  have hc : k * (N + m + 1) ^ n + 1 ≤ V := by
    have h1 : (N + m + 1) ^ n ≤ T ^ T :=
      (Nat.pow_le_pow_left hb n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : k * (N + m + 1) ^ n ≤ T * T ^ T := Nat.mul_le_mul (by omega) h1
    have h4 : T * T ^ T ≤ (T + 2) ^ (T + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (by omega) _
    have h5 : (T + 2) ^ (T + 2) = (T + 2) ^ (T + 1) * (T + 2) := pow_succ _ _
    have abv_100 : 1 ≤ (T + 2) ^ (T + 1) := Nat.one_le_pow _ _ (by omega)
    have h7 := hG.2 T
    have h_loc_9582 : (T + 2) ^ (T + 1) + 1 ≤ (T + 2) ^ (T + 1) * (T + 2) := by
      have h_loc_102 : (T + 2) ^ (T + 1) * (T + 2) = (T + 2) ^ (T + 1) * T + 2 * (T + 2) ^ (T + 1) := by ring
      omega
    omega
  refine ⟨by omega, ?_⟩
  calc (k * (N + m + 1) ^ n + 1) ^ 3 ≤ V ^ 3 := Nat.pow_le_pow_left hc 3
    _ ≤ G V := pow_le_of_prime_power_window hG (by omega)

end Bounds

theorem coeff_height_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ coeffHeight_1 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

end subfield_growth_condition_1

open subfield_growth_condition_1 in
theorem subfield_growth : subfield_growth_condition_1 := by
  intro G G' blo_104 g m F ι κ _ _ _ _ f hcard hf h0 b
  classical
  have hG := blo_104.1
  have hS : 0 ≤ ∑ j, coeffHeight_1 (f j) + (finrank ℚ F : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun j _ => coeff_height_nonneg _) (Nat.cast_nonneg _)
  have h4 : G^[4] g ≤ G' g := iterate_le_majorant blo_104 g (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push_neg at h
      have := congrFun (h0 (fun _ => 1) fun k => by rw [hC k, h k]; simp) b
      simp at this
    set c := (f k₀).coeff 0 with hc
    have h_inj_122 : f k₀ = C c := hC k₀
    have h1 : (1 : ℝ) ≤ G' g := by
      have h' : G^[1] g ≤ G^[4] g := maj_100 hG g (by norm_num)
      have : g < G' g := (lt_prime_power_window hG g).trans_le (h'.trans h4)
      exact_mod_cast (by omega : 1 ≤ G' g)
    refine ⟨0, fun k => if k = k₀ then C c⁻¹ else 0, ?_, fun k => ?_⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_zero]
      rw [h_inj_122, ← C_mul, inv_mul_cancel₀ hk₀, C_1]
    · dsimp only
      split_ifs with hk
      · refine ⟨by simp, ?_⟩
        have hle : logHeight₁ c ≤ coeffHeight_1 (f k₀) := by
          unfold coeffHeight_1
          rw [h_inj_122, C_apply, support_monomial, if_neg hk₀, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        have hle' : coeffHeight_1 (f k₀) ≤ ∑ j, coeffHeight_1 (f j) :=
          Finset.single_le_sum (fun j _ => coeff_height_nonneg (f j)) (Finset.mem_univ k₀)
        have com_102 : coeffHeight_1 (C c⁻¹ : MvPolynomial ι F) = logHeight₁ c := by
          unfold coeffHeight_1
          rw [C_apply, support_monomial, if_neg (inv_ne_zero hk₀), Finset.sum_singleton, coeff_monomial, if_pos rfl,
            logHeight₁_inv]
        rw [com_102]
        have hmul := le_mul_of_one_le_left hS h1
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        linarith
      · refine ⟨by simp, ?_⟩
        simp only [coeffHeight_1, support_zero, Finset.sum_empty]
        exact mul_nonneg (Nat.cast_nonneg _) hS
  · obtain ⟨N, -, hN, hmem⟩ := homogeneous_system_trivial_zero_bound f hm hf h0 b
    have h_loc_11548 : X b ^ (N + m) ∈ Ideal.span (Set.range f) := by
      rw [pow_add]
      exact Ideal.mul_mem_right _ _ hmem
    obtain ⟨a, ha, hab⟩ := exists_span_coefficients_of_pow_mem f hf (by omega : m ≤ N + m) b h_loc_11548
    obtain ⟨hb1, hb2⟩ := exists_iterated_exponential_bound (g := g) (n := Fintype.card ι) (k := Fintype.card κ) (m := m) (N := N) hG (by omega) (by omega) (by omega) hN
    refine ⟨N + m, a, ha, fun k => ⟨(hab k).1.totalDegree_le.trans (by omega), (hab k).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb2.trans h4) hS

end Corollaries_1.LogCotangent_1
