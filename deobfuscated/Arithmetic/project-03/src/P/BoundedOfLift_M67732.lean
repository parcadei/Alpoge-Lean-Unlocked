module
public import P.BoundedIntegralPolynomialData_M76093

public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1

private theorem bounded_of_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem PolynomialEliminationData.sized_mono_2 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : PolynomialEliminationData ι}
    {g g' : ℕ} (h : 𝒟.Sized_1 g) (hg : g ≤ g') : 𝒟.Sized_1 g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => bounded_of_lift ((h.bounded l).2 k) hg⟩
  pos := h.pos
  bounded_family := bounded_of_lift h.bounded_family hg
  section_derivative_dvd := h.section_derivative_dvd
  lead_dvd_error := h.lead_dvd_error

private theorem prime_power_window_lower_bound {G : ℕ → ℕ} (hG : Num_100 G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem self_le_of_prime_power_window_2 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem growth_iterate_monotone {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact self_le_of_prime_power_window_2 hG _

private theorem nine_mul_add_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := prime_power_window_lower_bound hL.1          _
    _ ≤ G^[99] g := growth_iterate_monotone hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem growth_bound_add {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := prime_power_window_lower_bound     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := growth_iterate_monotone hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem weight_filtration_mono_threshold (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => (mem_iff_support_weight_le (p := p)).2 fun a ha => ((mem_iff_support_weight_le (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem padic_polynomial_map_pow (hC : polynomial_section_condition) (f : MvPolynomial ι ℤ) (n : ℕ) :
    padic_polynomial_hom p K (f ^ n) = padic_polynomial_hom p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem padic_eval_eq_frobenius (hC : polynomial_section_condition) (x : WittCoordinateLift p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (padic_polynomial_hom p K f) = (aeval x f).coeff 0 ^ p := by
  rw [padic_polynomial_hom, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem padic_variable_mem_weight_filtration (hC : polynomial_section_condition) (u : ι) :
    padic_polynomial_hom p K (X u) ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [padic_polynomial_hom, hp] using pow_mem_weight_filtration_4 h0 p

theorem polynomial_family_bound_holds : polynomial_witness_of_weight_and_ring := by
  intro hC hRS G G' hL h_le_7064 hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, h_loc_2086, -⟩ := h_le_7064 ι 𝒟 g hg
  refine ⟨9 * G g + 2, nine_mul_add_le_lift hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (PolynomialEliminationData.sized_mono_2 hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (growth_bound_add hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ h_loc_6642 hP hR hV hx₀ eva_108 => ?_⟩
  have h_loc_20594 : ∀ x : WittCoordinateLift p ι K, witt_polynomial_system (Set.range 𝒟.rel) 𝒟.E x →
      witt_polynomial_system (Set.range 𝒟.rel) 𝒟.exists_section_derivative_matrix x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.section_derivative_dvd
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := h_loc_20594 x₀ hx₀
  have h_ne_zero_968 : (aeval_witt_coordinates p K 𝒟.exists_section_derivative_matrix).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.exists_section_derivative_matrix).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.exists_section_derivative_matrix (G g) hS (fun l => (hrel l).1) h_loc_2086.1 p K hp h_ne_zero_968
  have h_le_4758 : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (self_le_of_prime_power_window_2 hL.1 _)
  have exists_weighted_homogeneous_monic_relation : ∀ Q ∈ weight_filtration_1 p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ weight_filtration_1 p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine weight_filtration_mono_threshold p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (pow_mem_weight_filtration_4 hQ a))
    push_cast at h_le_4758 ⊢
    linarith
  have hu := padic_variable_mem_weight_filtration p K hC u
  have hA : P ^ a - padic_polynomial_hom p K (X u) ^ a * R ^ a ∈
      weight_filtration_1 p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (weight_filtration_mono_threshold p K ?_ (pow_mem_weight_filtration_4 hP a))
      (weight_filtration_mono_threshold p K ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hu a) (pow_mem_weight_filtration_4 hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h_loc_5765 := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, padic_eval_eq_frobenius p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (padic_polynomial_hom p K 𝒟.E ^ e * (P ^ a - padic_polynomial_hom p K (X u) ^ a * R ^ a)) =
      padic_polynomial_hom p K 𝒟.E ^ e * (𝒯 (P ^ a) - padic_polynomial_hom p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← padic_polynomial_map_pow p K hC 𝒟.E e, hT.map_mul_left_1, map_sub, ← padic_polynomial_map_pow p K hC (X u) a, hT.map_mul_left_1]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (pow_mem_weight_filtration_4 h_loc_6642 a),
    exists_weighted_homogeneous_monic_relation P hP, exists_weighted_homogeneous_monic_relation R hR, key ▸ h_loc_5765, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ eva_108)

end w_arith.scalar_extension_condition_1.EffectiveForm_1
