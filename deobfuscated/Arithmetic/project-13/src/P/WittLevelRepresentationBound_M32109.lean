import P.ExistsChartForParameterFiber_M12801
import P.BoundedAdjoinMono_M89857
import P.MatrixMeasureMulLe_M23272
import P.EvalWeightedHomogeneousScale_M33132
import P.PrimeFiniteCriterion_M79257
import P.ExistsBoundedStabilizerLift_M91705
import P.FiltrationBreakpoints_M42678
import P.FgAdjoinAndIsTranscendenceBasis_M22837
import P.GradedWittAction_M49165
import P.BoundedAdjoinMono_M32990
import P.GradedWittAction_M34490
import P.BoundedAdjoinMono_M99769
import P.BoundedAdjoinMono_M26124

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace parameter_fiber_polynomial_interpolation

theorem index_le_mul_sum (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : Mat_100 fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, exists_ring_maps_with_nilpotent_images p I l := by
  simp only [index, exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem pow_mem_witt_evaluation_submodule (exists_bihomogeneous_coordinates : SeparatingFormFamily.polynomial_elimination_condition_70) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ witt_evaluation_submodule p K n x a) : ∀ N : ℕ, y ^ N ∈ witt_evaluation_submodule p K n x (N * a)
  | 0 => by simpa using (exists_bihomogeneous_coordinates p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (exists_bihomogeneous_coordinates p K n η S x).2.2.1 _ _ _ _ (pow_mem_witt_evaluation_submodule exists_bihomogeneous_coordinates p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem pow_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, pow_coeff_zero a n, pow_succ]

end parameter_fiber_polynomial_interpolation

open parameter_fiber_polynomial_interpolation

theorem polynomial_interpolation : parameter_fiber_polynomial_interpolation := by
  intro exists_bihomogeneous_coordinates dom G finite_encoding_criterion m D
  obtain ⟨e, he, product_index_transfer⟩ := finite_encoding_criterion m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk hei_109
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.g_lt_prime
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := product_index_transfer p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.witt_auxiliary_polynomial_of_char_p.1 hc.witt_auxiliary_polynomial_of_char_p.2.1 fun I
      hI => by
    refine hei_109 I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, exists_ring_maps_with_nilpotent_images p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have projection_intertwines_matrix : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (polynomial_complexity_bound_6 m D (s + r)) I
        ≤ polynomial_complexity_bound_6 m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (index_le_mul_sum p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (generated_degree_bound m D (s + r) + 1) * p ^ m := by
          rw [generated_degree_bound, ← mul_assoc, add_mul, one_mul]; omega
  have lw := exists_bihomogeneous_coordinates p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.val_111.2 f
    have le := exists_bihomogeneous_coordinates p K (m + 1) _ S (P.eval2_pderiv_sum_smul_map z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [pow_coeff_zero, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.deg_101.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have h_loc_6084 : bounded_adjoin_representation p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, pow_coeff_zero]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (pow_mem_witt_evaluation_submodule exists_bihomogeneous_coordinates p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : witt_evaluation_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => h_loc_6084).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : witt_evaluation_submodule p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤
          witt_evaluation_submodule p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [pow_coeff_zero, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
          ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', combine_arithmetic_bounds⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := pow_mem_witt_evaluation_submodule exists_bihomogeneous_coordinates p K (m + 1) w _ _ (combine_arithmetic_bounds 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
          (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans
          (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation polynomial_elimination_condition_70)
open w_arith.FixedDegree_1.WittEvaluationSpaces

namespace absolute_growth_of_uniform_polynomial_bound

theorem le_window_of_le_pow {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) :
    x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem generated_degree_add_le {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + polynomial_complexity_bound_6 m D n + generated_degree_bound m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold generated_degree_bound polynomial_complexity_bound_6
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
        (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤
      (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem auxiliary_power_bounds {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem exponential_scale_bound {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (generated_degree_bound m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold generated_degree_bound polynomial_complexity_bound_6
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith

theorem twice_succ_le_complexity (m D n : ℕ) : 2 * m + 2 ≤ polynomial_complexity_bound_6 m D n := by
  unfold polynomial_complexity_bound_6
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem twice_mul_product_le {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem mul_le_shift_sq {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem fifth_pow_add_fourth_le {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤
    (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 :=
      Nat.pow_le_pow_left (by have := auxiliary_power_bounds hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have h_loc_21707 : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem eleventh_pow_le {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (auxiliary_power_bounds hw) 11
  rwa [← pow_mul] at h

def theta_coordinate_products (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def witt_level_evaluation {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : SplitIndexSystem s r φ) (z : WeightedLevelRepresentation s r φ (WittVector p S))
        (Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then weighted_coordinate_set p m Γ T (a / L) (s - a % L) P z Q else
      {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem split_witt_coordinate_estimate {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type}
    [Field K]
    [CommRing S] [Algebra K S] {P : SplitIndexSystem s r φ} {z : WeightedLevelRepresentation s r φ (WittVector p S)}
    {Q : AnalyticCoordinateData K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (h_loc_132 : s < j + L) (ha : θ' * L + (s - j) < a) :
    weighted_coordinate_set p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, witt_level_evaluation p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have height_ratio_le : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have orbit_height : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold witt_level_evaluation
  simp only [hc, ↓reduceIte, height_ratio_le, orbit_height, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem prime_polynomial_bound_mono (h_loc_6413 : polynomial_degree_condition_115) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : WeightedLevelRepresentation s r φ (WittVector p S))
    (h : k ≤ k') :
    witt_coordinate_span p m k ρ z ≤ witt_coordinate_span p m k' ρ z := by
  unfold witt_coordinate_span
  exact h_loc_6413 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (witt_constraint_polynomials (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem witt_level_representation_bound (hL : polynomial_elimination_condition_70) (h_loc_6413 : polynomial_degree_condition_115) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : WeightedLevelRepresentation s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k)
    (hk : k' ≤ k) :
    Submodule.span K {b} * witt_evaluation_submodule p K (m + 1) y c ⊔ (𝔄 ⊔ witt_coordinate_span p m k' ρ z) * witt_evaluation_submodule p K
        (m + 1) w c ≤
      Submodule.span K {b} * witt_evaluation_submodule p K (m + 1) y k ⊔ (𝔄 ⊔ witt_coordinate_span p m k ρ z) * witt_evaluation_submodule p K
          (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (witt_evaluation_submodule_mono hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (prime_polynomial_bound_mono h_loc_6413 ρ z hk) _)
        (witt_evaluation_submodule_mono hL w (by exact_mod_cast hc)))

theorem witt_evaluation_submodule_le_sup (hL : polynomial_elimination_condition_70) {n h_loc_8047 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S)
    (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : h_loc_8047 + c₄ ≤ k) :
    Submodule.span K {b} * witt_evaluation_submodule p K n y c₄ ⊔ 𝔄 * witt_evaluation_submodule p K n w h_loc_8047 * witt_evaluation_submodule p K n w c₄ ≤
      Submodule.span K {b} * witt_evaluation_submodule p K n y k ⊔ (𝔄 ⊔ 𝓡) * witt_evaluation_submodule p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (witt_evaluation_submodule_mono hL _
      (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact witt_evaluation_submodule_mono hL w (show (h_loc_8047 : ℝ) + c₄ ≤ k by exact_mod_cast hc)
      (mul_mem_witt_evaluation_submodule hL w hy hy')

end Spaces

end absolute_growth_of_uniform_polynomial_bound

theorem polynomial_vanishing_condition_holds_2 : absolute_growth_of_uniform_polynomial_bound := by
  intro h_loc_17609 hL h_loc_7224 h_le_13 h_loc_6413 _ h_loc_22189 h_loc_2468 G h_arg_12345 m D
  obtain ⟨e, he, hE⟩ := h_arg_12345 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN h_loc_10976 hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := polynomial_complexity_bound_6 m D (s + r)
  set Θ := generated_degree_bound m D (s + r)
  set L := s + 1 - P.j₁
  have h_lt_325 : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, absolute_growth_of_uniform_polynomial_bound.exponential_scale_bound (by omega) (by omega),
      absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s L Θ, ?_, ?_⟩
  · intro a j h
    unfold absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a h_lt_325
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ h_arg_8497 h_loc_4696 h_arg_1830 h_loc_5702 h_arg_7048 h_exists_166 h_arg_12061 k hk
  have hC : P.WittPolynomialSystem p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, h_loc_10976, hB, by omega, hp, hρ, h_arg_8497, h_loc_4696, h_arg_1830, h_loc_5702, h_arg_7048, h_exists_166, h_arg_12061⟩
  have h_loc_4299 : ∀ l, bounded_adjoin_representation p K (m + 1) w g (z.x l) ∧ ∀ transfer_of_algebraic_independent_images,
      bounded_adjoin_representation p K (m + 1) w g (z.ν l transfer_of_algebraic_independent_images) := h_arg_12061.1
  obtain ⟨-, exists_weighted_homogeneous_monic_relation, -⟩ := h_arg_8497
  set kw := m + Γ + Θ + (g + 1) ^ 3 with h_le_3285
  have h_le_6997 : kw ≤ (g + 2) ^ 6 := absolute_growth_of_uniform_polynomial_bound.generated_degree_add_le (by omega) (by omega) (by omega)
  have h_le_5140 : 2 * m + 2 ≤ Γ := absolute_growth_of_uniform_polynomial_bound.twice_succ_le_complexity m D (s + r)
  set gen := absolute_growth_of_uniform_polynomial_bound.witt_level_evaluation p m Γ T Θ L e P z Q with hgen
  set polynomial_matrix_identity_and_normalization := witt_evaluation_submodule p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have h_le_2504 : ∀ a measure_parameter, measure_parameter ≤ Θ → measure_parameter * L + (s - P.j₁) < a →
      wit_100 p m Γ (measure_parameter + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * polynomial_matrix_identity_and_normalization) := fun a measure_parameter hθ hlt =>
    h_loc_2468 p m D W T θ B e t g Γ measure_parameter kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (absolute_growth_of_uniform_polynomial_bound.split_witt_coordinate_estimate hθ hjs (by omega) hlt)
  have bounded_field_representation_one : (1 : S) ∈ witt_evaluation_submodule p K (m + 1) w k :=
    witt_evaluation_submodule_mono hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := h_loc_7224 p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, exists_ring_maps_with_nilpotent_images p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => exists_weighted_homogeneous_monic_relation b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l transfer_of_algebraic_independent_images, bounded_adjoin_representation p K (m + 1) w (2 * g : ℕ) (P.indexed_block_matrix z j l transfer_of_algebraic_independent_images) := by
    intro j l transfer_of_algebraic_independent_images
    have hf : bounded_adjoin_representation p K (m + 1) w g (P.valuation_comparison_of_linear_forms z j l transfer_of_algebraic_independent_images) := by
      unfold SplitIndexSystem.valuation_comparison_of_linear_forms
      split_ifs
      · exact (h_loc_4299 l).2 _
      · exact bounded_adjoin_one hL w g
      · exact bounded_adjoin_zero hL w g
    rw [two_mul]
    exact bounded_adjoin_representation_mul hL w (h_loc_4299 l).1 hf
  have h_subset_102 : ∀ θ' j, weighted_coordinate_set p m Γ T θ' j P z Q ⊆ (witt_evaluation_submodule p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, bounded_adjoin_representation p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      boa_100 hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (h_loc_4299 l).1
    refine witt_evaluation_submodule_mono hL w ?_ (h_le_13 p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x
        (P.indexed_block_matrix z j) w Q I hQ hx
      fun l transfer_of_algebraic_independent_images => hcols j l transfer_of_algebraic_independent_images)
    exact_mod_cast absolute_growth_of_uniform_polynomial_bound.le_window_of_le_pow
        (absolute_growth_of_uniform_polynomial_bound.twice_mul_product_le (by omega) (by omega)) (by norm_num) hk
  have ten_101 : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ witt_evaluation_submodule p K (m + 1) w k := by
    have h0 := pow_mem_witt_evaluation_submodule_1 hL w ((h_loc_4299 P.l₁).1 0 (by omega)) (e * p ^ m)
    refine witt_evaluation_submodule_mono hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
        ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast absolute_growth_of_uniform_polynomial_bound.le_window_of_le_pow (absolute_growth_of_uniform_polynomial_bound.mul_le_shift_sq (by omega))
        (by norm_num) hk
  have differential_compatibility_5 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    absolute_growth_of_uniform_polynomial_bound.le_window_of_le_pow (absolute_growth_of_uniform_polynomial_bound.fifth_pow_add_fourth_le h_le_6997) (by norm_num) hk
  refine h_loc_17609 K S φ (witt_evaluation_submodule p K (m + 1) w k) (witt_coordinate_span p m k ρ z) _ _ gen bounded_field_representation_one ?_ ?_
  · intro a ha y hy
    by_cases h_ne_zero_72 : a < (Θ + 1) * L
    · have hy' : y ∈ weighted_coordinate_set p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, absolute_growth_of_uniform_polynomial_bound.witt_level_evaluation, h_ne_zero_72, ↓reduceIte] using hy
      refine ⟨h_subset_102 _ _ hy', fun f => ?_⟩
      have orbit_height := Nat.mod_lt a h_lt_325
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h_ne_zero_72))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have extended_function_family : absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products, h_ne_zero_72]
      have h_lt_1077 : wit_100 p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * polynomial_matrix_identity_and_normalization) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact h_le_2504 a q (by omega) (by omega)
      have hst := h_loc_22189 p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC h_le_5140
        (by rw [h_le_3285]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) h_lt_1077
        (by simp only; omega)
        (fun j' hj' h_arg_7949 => by
          simp only at hj'
          exact absolute_growth_of_uniform_polynomial_bound.split_witt_coordinate_estimate hθ h_arg_7949 (by omega) (by omega)) hy'
      have h_le_6416 : (2 * g + kw + 2) ^ 11 ≤ k :=
        absolute_growth_of_uniform_polynomial_bound.le_window_of_le_pow (absolute_growth_of_uniform_polynomial_bound.eleventh_pow_le h_le_6997) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s L Θ a) f).coeff 0 ^ p ^ m} *
          witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z (absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s L Θ a) f) k ⊔ _
      rw [extended_function_family]
      exact absolute_growth_of_uniform_polynomial_bound.witt_level_representation_bound hL h_loc_6413 ρ z w _ _ _ h_le_6416
        (absolute_growth_of_uniform_polynomial_bound.le_window_of_le_pow h_le_6997 (by norm_num) hk) hst
    · have h_loc_14304 : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, absolute_growth_of_uniform_polynomial_bound.witt_level_evaluation,  h_ne_zero_72, ↓reduceIte, Set.mem_singleton_iff]
            using hy
      subst hy'
      refine ⟨ten_101, fun f => ?_⟩
      have extended_function_family : absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s      L Θ a = none := by simp [absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products, h_ne_zero_72]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * polynomial_matrix_identity_and_normalization) hC (by omega) le_rfl
        (h_le_2504 a Θ le_rfl (by rw [h_loc_14304, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s L Θ a) f).coeff 0 ^ p ^ m} *
          witt_evaluation_submodule p K (m + 1) (P.eval2_pderiv_sum_smul_map z  (absolute_growth_of_uniform_polynomial_bound.theta_coordinate_products s L Θ a) f) k ⊔ _
      rw [extended_function_family]
      exact absolute_growth_of_uniform_polynomial_bound.witt_evaluation_submodule_le_sup hL w _          _ _ _ differential_compatibility_5 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * polynomial_matrix_identity_and_normalization) hC (by omega) le_rfl
      (h_le_2504 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_))
        (witt_evaluation_submodule_mono hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, absolute_growth_of_uniform_polynomial_bound.witt_level_evaluation, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast absolute_growth_of_uniform_polynomial_bound.le_window_of_le_pow le_rfl (by norm_num) hk

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1

theorem number_field_absolute_value_condition_holds_2 : absolute_value_growth_of_degree_bound :=
  reduction_of_auxiliary_conditions submodule_field_condition polynomial_relation_holds prime_finite_criterion augment_matrix polynomial_evaluation_condition_holds_1
      index_sum_normalized polynomial_exponent_bound_mono coeff_map_add_smul_mem_witt_eval_submodule weight_filtration_le_of_reindex polynomial_degree_bound_holds_2 polynomial_representation_1 transfer_polynomial_parameters
          fixed_degree_transfer polynomial_separation_criterion reduce_auxiliary_polynomial mv_polynomial_identity_holds auxiliary_growth_estimate polynomial_interpolation
              polynomial_vanishing_condition_holds_2

end w_arith.FixedDegree_1
