module
public import P.ModelLiftingPrinciples_M44629

public section

noncomputable section
namespace Corollaries_1.PolynomialAdjoin.is_adapted_family
open Polynomial Real IntermediateField w_arith.V.EffectiveForm_1 Corollaries_1.Curves_1

namespace AdjoinedField

private theorem degree_le_of_monic_relation {k K : Type} [Field k] [Field K] [Algebra k K] {P q : k[X][X]} {x y : K}
    (h : IntegralProjectiveFamily P x y) (hq : q.Monic) (hy : q.eval₂ (aeval x : k[X] →ₐ[k] K).toRingHom y = 0) :
    P.natDegree ≤ q.natDegree := by
  let ψ : k[X] →+* k⟮x⟯ := (aeval (AdjoinSimple.gen k x)).toRingHom
  have hψ : (algebraMap k⟮x⟯ K).comp ψ = (aeval x : k[X] →ₐ[k] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [ψ]
    · simp [ψ]
  have hq' : (q.map ψ).Monic := hq.map ψ
  have scaled_root_bound : aeval y (q.map ψ) = 0 := by rw [aeval_def, eval₂_map, hψ]; exact hy
  have hint : IsIntegral k⟮x⟯ y := ⟨q.map ψ, hq', scaled_root_bound⟩
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ q.natDegree := by
    rw [← hq.natDegree_map ψ]
    exact natDegree_le_of_dvd (minpoly.dvd _ y scaled_root_bound) hq'.ne_zero
  have htop : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (k⟮x⟯⟮y⟯).restrictScalars k := by
      rw [adjoin_simple_adjoin_simple, h.adjoin_eq]
      trivial
    exact hz
  have hfin := adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top'] at hfin
  rw [h.natDegree_eq, hfin]
  exact hle

private theorem irreducible {k K : Type} [Field k] [Field K] [Algebra k K] {P : k[X][X]} {x y : K} (hP : P.Monic)
    (h : IntegralProjectiveFamily P x y) : Irreducible P := by
  rw [hP.irreducible_iff_natDegree]
  refine ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := h.natDegree_pos
    rw [h1, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = P.natDegree := by rw [← hfg, hf.natDegree_mul hg]
    have scaled_root_bound := h.root
    rw [← hfg, eval₂_mul, mul_eq_zero] at scaled_root_bound
    rcases scaled_root_bound with hr | hr
    · have := degree_le_of_monic_relation h hf hr
      omega
    · have := degree_le_of_monic_relation h hg hr
      omega

private theorem integral_pair_mono {P : ℚ[X][X]} {J J' : ℝ} {T : Finset (ℚ × ℚ)} (h : integral_pair_condition P J T) (blo_104 : J ≤ J') :
    integral_pair_condition P J' T :=
  fun z hz => ⟨(h z hz).1.trans blo_104, (h z hz).2.1.trans blo_104, (h z hz).2.2⟩

private theorem degree_le_mono {P : ℚ[X][X]} {n m : ℕ} (h : DegreeLe_1 P n) (hnm : n ≤ m) : DegreeLe_1 P m :=
  ⟨h.1.trans hnm, fun i => (h.2 i).trans hnm⟩

private theorem represents_fraction_height_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {A : k[X][X]} {B : k[X]}
    (hab : a ≤ b) (h : represents_fraction S d a A B) : represents_fraction S d b A B :=
  ⟨h.1, fun i => (h.2.1 i).trans hab, h.2.2.1, h.2.2.2.1.trans hab, h.2.2.2.2⟩

private theorem rational_pair_mono {k : Type} [Field k] {S : k → Prop} {d a b : ℕ} {T : Finset (ℚ × ℚ)}
    (hab : a ≤ b) (h : rational_pair_condition S d a T) : rational_pair_condition S d b T := by
  obtain ⟨A, A', B, e, E, hf, hf', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A, A', B, e, E, represents_fraction_height_mono hab hf, represents_fraction_height_mono hab hf', h1, h2, h3, h4.trans hab, h5⟩

private theorem exists_uniform_power_bound (n : ℕ) : n ≤ (n + 2) ^ 4 :=
  (Nat.le_add_right n 2).trans (Nat.le_self_pow (by norm_num) _)

private theorem common_iterate_bound {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : (n + 2) ^ 4 ≤ G^[2] n :=
  hG.pow_le_iterate_succ_of_prime_power_window (i := 1) (by simpa using (hG.weight_lt_of_boundary_bound n).le)
    (by have := hG.add_two_le_majorant_1 n; simp only [Function.iterate_one]; omega)

private theorem mul_sq_mul_le_fourth_pow {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : 16 * n ^ 3 ≤ G^[2] n := by
  have h0 : (16 * n ^ 3 : ℤ) ≤ ((n : ℤ) + 2) ^ 4 := by
    nlinarith [sq_nonneg ((n : ℤ) * ((n : ℤ) - 4)), sq_nonneg (n : ℤ), (Int.natCast_nonneg n)]
  have h1 : 16 * n ^ 3 ≤ (n + 2) ^ 4 := by exact_mod_cast h0
  exact h1.trans (common_iterate_bound hG n)

private theorem polynomial_cost_le_iterate {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : G ((n + 2) ^ 4) * (n + 1) ≤ G^[4] n := by
  have a2 : G ((n + 2) ^ 4) ≤ G^[3] n := hG.apply_le_iterate_succ (common_iterate_bound hG n)
  have a3 : n + 1 ≤ G^[3] n := by have := hG.add_le_iterate_succ_of_le_iterate_2 3 n; omega
  exact hG.mat_101 a2 a3

private theorem geometric_recurrence_bound {G : ℕ → ℕ} (hG : Num_100 G) (n : ℕ) : 3 * G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[6] n := by
  have iterate_two_pow_le_ack : G (G ((n + 2) ^ 4) * (n + 1)) ≤ G^[5] n := hG.apply_le_iterate_succ (polynomial_cost_le_iterate hG n)
  have a3 : 3 ≤ G^[5] n := by have := hG.add_le_iterate_succ_of_le_iterate_2 5 n; omega
  exact hG.mat_101 a3 iterate_two_pow_le_ack

private theorem exp_le_pow_mul_exp {a J : ℝ} (n : ℕ) (ha : 1 ≤ a) (blo_104 : 0 ≤ J) :
    exp (a * max 1 J / (a * (n + 1) + 1)) ≤ 3 * exp (J / (n + 1)) := by
  have hJ' : 0 < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax : max 1 J ≤ J + 1 := max_le (by linarith) (by linarith)
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : a * max 1 J / (a * (n + 1) + 1) ≤ max 1 J / (n + 1) := by
    rw [div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h2 : max 1 J / (n + 1) ≤ J / (n + 1) + 1 := by
    rw [div_add_one hn.ne', div_le_div_iff_of_pos_right hn]
    have : (1 : ℝ) ≤ n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    linarith
  calc exp (a * max 1 J / (a * (n + 1) + 1)) ≤ exp (J / (n + 1) + 1) := exp_le_exp.2 (h1.trans h2)
    _ = exp 1 * exp (J / (n + 1)) := by rw [exp_add, mul_comm]
    _ ≤ 3 * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le

private theorem integral_pair_bound_of_lattice_criterion {G : ℕ → ℕ} (hG : Num_100 G) (adapted_family_of_lift : binary_lattice_criterion G) (polynomial_condition_of_lift : exponent_pair_criterion G) {n : ℕ} {J : ℝ}
    (blo_104 : 0 ≤ J) {P : ℚ[X][X]} {T : Finset (ℚ × ℚ)} (hm : P.Monic) (hi : Irreducible P) (hd : DegreeLe_1 P n)
    (hz : integral_pair_condition P J T) (hD : rational_pair_condition (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T) :
    (T.card : ℝ) ≤ (3 * G (G ((n + 2) ^ 4) * (n + 1)) : ℕ) * exp (J / (n + 1)) := by
  have hJ1 : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  obtain ⟨F, _, _, hF, hDF⟩ := adapted_family_of_lift P.natDegree ((n + 2) ^ 4) (max 1 J) T (hd.1.trans (exists_uniform_power_bound n)) hJ1
    (fun z h_loc_16434 => ⟨(hz z h_loc_16434).1.trans (le_max_right _ _), (hz z h_loc_16434).2.1.trans (le_max_right _ _)⟩) hD
  have h_loc_13319 : (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := (hG.weight_lt_of_boundary_bound _).le
  have hF' : G ((n + 2) ^ 4) ≤ G ((n + 2) ^ 4) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have h_loc_13632 : 2 * (n + 2) ^ 4 ≤ G ((n + 2) ^ 4) := by
    have := hG.lev_100 (i := 0) (b := (n + 2) ^ 4) (x := (n + 2) ^ 4) (y := (n + 2) ^ 4) le_rfl le_rfl
    exact (by omega : 2 * (n + 2) ^ 4 = (n + 2) ^ 4 + (n + 2) ^ 4) ▸ this
  have h1 : (1 : ℝ) ≤ G ((n + 2) ^ 4) := by
    have := hG.add_two_le_majorant_1 ((n + 2) ^ 4)
    exact_mod_cast (by omega : 1 ≤ G ((n + 2) ^ 4))
  have h_loc_10784 : (1 : ℝ) ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith
  have h_le_2654 : J ≤ G ((n + 2) ^ 4) * max 1 J := by nlinarith [le_max_right 1 J]
  have hn : n ≤ G ((n + 2) ^ 4) * (n + 1) := ((exists_uniform_power_bound n).trans h_loc_13319).trans hF'
  have hc := polynomial_condition_of_lift (G ((n + 2) ^ 4) * (n + 1)) (G ((n + 2) ^ 4) * max 1 J) P T F h_loc_10784 hm hi
    (degree_le_mono hd hn) (integral_pair_mono hz h_le_2654) ⟨hF.1.trans hF', hF.2⟩ (rational_pair_mono (h_loc_13632.trans hF') hDF)
  have he := exp_le_pow_mul_exp n h1 blo_104
  push_cast at hc ⊢
  calc (T.card : ℝ) ≤ _ := hc
    _ ≤ G (G ((n + 2) ^ 4) * (n + 1)) * (3 * exp (J / (n + 1))) :=
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ = _ := by ring

end AdjoinedField

open AdjoinedField in
theorem monic_condition_of_exponent_pair (model : unit_discriminant_reduction) (common : dedekind_uniform_bound_2) (G G' : ℕ → ℕ) (hG : w_arith.V.EffectiveForm_1.Lift G G')
    (high : Corollaries_1.Curves_1.nat_function_growth_condition_2 G) (adapted_family_of_lift : Corollaries_1.PolynomialAdjoin.is_adapted_family.binary_lattice_criterion G)
    (polynomial_condition_of_lift : exponent_pair_criterion G) : uniform_bivariate_bound_1 Polynomial.Monic G' := by
  intro n J K _ _ P x y T blo_104 h_loc_11649 h_loc_17065 orbit_height hd hprim hm hz
  have hi : Irreducible P := irreducible hm orbit_height
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have integral_coordinate_specialization : ∀ B : ℕ, T.card ≤ B → B ≤ G' n → (T.card : ℝ) ≤ G' n * exp (J / (n + 1)) := fun B h1 h2 =>
    calc (T.card : ℝ) ≤ G' n := by exact_mod_cast h1.trans h2
      _ ≤ G' n * exp (J / (n + 1)) := le_mul_of_one_le_right (Nat.cast_nonneg _) parabolic_lie_automorphism_exp_of_nilpotent_ad
  by_cases hg : 2 ≤ prime_matrix_condition_of_siegel_geometry ℚ K
  · refine integral_coordinate_specialization (G (n + 1)) ?_ (hG.le (hG.1.apply_le_iterate_succ (i := 1) (by simpa using hG.1.add_le_iterate_succ_of_le_iterate_2 1 n)) (by norm_num))
    have h_loc_4613 := high n ℚ K P x y h_loc_11649 hg orbit_height hd hprim
    rw [Module.finrank_self] at h_loc_4613
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun z h_loc_16434 => (hz z h_loc_16434).2.2
    have h := (Set.encard_le_encard hsub).trans h_loc_4613
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hg1 : prime_matrix_condition_of_siegel_geometry ℚ K = 1 := by omega
  have hpos : 0 < P.natDegree := orbit_height.natDegree_pos
  by_cases h_loc_13305 : ∀ z ∈ T, (derivative P).evalEval z.1 z.2 = 0
  · refine integral_coordinate_specialization (16 * n ^ 3) ?_ (hG.le (mul_sq_mul_le_fourth_pow hG.1 n) (by norm_num))
    have eva_108 : derivative P ≠ 0 := fun h => hpos.ne' (derivative_eq_zero.1 h)
    have hlt : (derivative P).natDegree < P.natDegree := natDegree_derivative_lt hpos.ne'
    have hcoeff : ∀ i, ((derivative P).coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_derivative, show ((i : ℚ[X]) + 1) = C ((i : ℚ) + 1) by simp]
      exact (natDegree_mul_C_le _ _).trans (hd.2 (i + 1))
    have hsub : (↑T : Set (ℚ × ℚ)) ⊆ {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧
        (derivative P).evalEval (z.1 : ℚ) (z.2 : ℚ) = 0} := fun z h_loc_16434 => ⟨(hz z h_loc_16434).2.2, by simpa using h_loc_13305 z h_loc_16434⟩
    have h := (Set.encard_le_encard hsub).trans (common ℚ n P (derivative P) hm hi hd eva_108 hlt hcoeff)
    rw [Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  simp only [not_forall] at h_loc_13305
  obtain ⟨z, h_loc_16434, h_loc_8439⟩ := h_loc_13305
  have hD := model K P x y z.1 z.2 n J T hm orbit_height hg1 hd (hz z h_loc_16434).2.2 h_loc_8439 hz
  refine (integral_pair_bound_of_lattice_criterion hG.1 adapted_family_of_lift polynomial_condition_of_lift blo_104 hm hi hd hz hD).trans
    (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hG.le (geometric_recurrence_bound hG.1 n) (by norm_num)

end Corollaries_1.PolynomialAdjoin.is_adapted_family
