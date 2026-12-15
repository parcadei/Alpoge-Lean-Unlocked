import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace integral_degree_bounds

variable {k : Type} [Field k]

theorem ncard_nth_roots [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have h_loc_4613 : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [h_loc_4613, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem reindex_twice {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ conjugate_dual_list_criterion j) ∘ conjugate_dual_list_criterion j = y := by
  funext i; simp [conjugate_dual_list_criterion]

def chart_fiber (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | four_coordinate_relation p.2.1 p.2.2 (x ∘ conjugate_dual_list_criterion p.1)}

def quadruple_fiber (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | four_term_equation p.2.1 p.2.2.1 p.2.2.2 (x ∘ conjugate_dual_list_criterion p.1)}

theorem fermat_family_eq_image (N : ℕ) : exists_finite_coordinates_of_rel_prime k N =
    chart_fiber '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [exists_finite_coordinates_of_rel_prime, chart_fiber, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem exceptional_family_eq_image : four_term_solution_families k =
    quadruple_fiber '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [four_term_solution_families, quadruple_fiber, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem chart_fiber_inj_on {N : ℕ} (hN : 0 < N) :
    Set.InjOn (chart_fiber (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', complex_coordinates⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' complex_coordinates
  have prime_measure_eq_1 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have mem_regular_away_iff : (![ζ, 1, 0, 0] ∘ conjugate_dual_list_criterion j) ∈ chart_fiber (j', ζ', η') := by
    rw [← h]; show four_coordinate_relation ζ η ((![ζ, 1, 0, 0] ∘ conjugate_dual_list_criterion j) ∘ conjugate_dual_list_criterion j)
    rw [reindex_twice]; simp [four_coordinate_relation]
  have h_mem_290 : (![0, 0, η, 1] ∘ conjugate_dual_list_criterion j) ∈ chart_fiber (j', ζ', η') := by
    rw [← h]; show four_coordinate_relation ζ η ((![0, 0, η, 1] ∘ conjugate_dual_list_criterion j) ∘ conjugate_dual_list_criterion j)
    rw [reindex_twice]; simp [four_coordinate_relation]
  have hj : j = j' := by
    have hA := mem_regular_away_iff.1
    fin_cases j <;> fin_cases j' <;> simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] at hA ⊢ <;> exact prime_measure_eq_1 hA
  subst hj
  have hA := mem_regular_away_iff.1
  have hB := h_mem_290.2
  simp only [reindex_twice] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem eighth_powers_of_first_zero [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : four_term_equation δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have h_le_7184 : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have map_ring_bifiltration_exp_mul_exp : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * h_le_7184
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (map_ring_bifiltration_exp_mul_exp - y 2 ^ 8 * h_le_7184 + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem exceptional_chart_inj_on [CharZero k] [IsAlgClosed k] :
    Set.InjOn (quadruple_fiber (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, prime_measure_eq_3, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ prime_measure_eq_3 hβ' hγ'
  have prime_bound_le : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_ne_zero_1056 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have h_ne_zero_669 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have h_le_5014 : δ' ≠ 0 := by rintro rfl; norm_num at prime_measure_eq_3
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have evr_100 : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have blm_100 : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have h_loc_18093 : four_term_equation δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have h_loc_16584 : four_term_equation δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination evr_100
    · simp; linear_combination blm_100
  have h_loc_3239 : r ^ 8 = 1 := by
    have := (eighth_powers_of_first_zero hδ hβ hγ h_loc_18093 rfl).1; simpa using this
  have h_le_6555 : s ^ 8 = -2 := by
    have := (eighth_powers_of_first_zero hδ hβ hγ h_loc_18093 rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, four_term_equation δ β γ y → y ∘ conjugate_dual_list_criterion j ∈ quadruple_fiber (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show four_term_equation δ β γ ((y ∘ conjugate_dual_list_criterion j) ∘ conjugate_dual_list_criterion j)
    rwa [reindex_twice]
  have hj : j = j' := by
    have hA := eighth_powers_of_first_zero prime_measure_eq_3 hβ' hγ' (mem _ h_loc_18093) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [conjugate_dual_list_criterion, Equiv.swap_apply_def, h_loc_3239, h_le_6555] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have mem_regular_away_iff := mem _ h_loc_18093
  have h_mem_290 := mem _ h_loc_16584
  simp only [quadruple_fiber, Set.mem_ofPred_eq, reindex_twice] at mem_regular_away_iff h_mem_290
  obtain ⟨h_le_2793, a2'⟩ := mem_regular_away_iff
  obtain ⟨h_loc_22413, h_loc_12487⟩ := h_mem_290
  simp at h_le_2793 a2' h_loc_22413 h_loc_12487
  have hr0 : r ≠ 0 := by rintro rfl; apply h_ne_zero_1056; simpa using a2
  have exc_101 : t ≠ 0 := by rintro rfl; apply h_ne_zero_669; simpa using evr_100
  have map_polynomial_family_comp : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * evr_100 + δ * h_loc_22413
  have h_diff_20 : (δ' - δ) * (δ' + δ) = 0 := by linear_combination prime_measure_eq_3 - hδ
  rcases mul_eq_zero.1 h_diff_20 with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have mixed_anticommutator : β' ^ 2 = β ^ 2 := mul_right_cancel₀ h_le_5014 (by linear_combination -map_polynomial_family_comp)
    have h_loc_7749 : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ h_le_5014 (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + h_le_2793 + s ^ 2 * h_loc_7749
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -blm_100 + h_loc_12487 - u ^ 2 * mixed_anticommutator
    simp only [mul_eq_zero, h_le_5014, hr0, exc_101, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have mixed_anticommutator : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ prime_bound_le (by linear_combination -map_polynomial_family_comp)
    have h_loc_7749 : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ prime_bound_le (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - h_le_2793 - s ^ 2 * h_loc_7749
    simp only [mul_eq_zero, prime_bound_le, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * mixed_anticommutator : β ^ 2 = 0) (pow_ne_zero 2 h_ne_zero_1056)

theorem fermat_disjoint_exceptional [CharZero k] : Disjoint (exists_finite_coordinates_of_rel_prime k 8) (four_term_solution_families k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have prime_measure_eq_1 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have prime_bound_le : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_ne_zero_669 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have mem_regular_away_iff : (![ζ, 1, 0, 0] ∘ conjugate_dual_list_criterion j) ∈ {x : Fin 4 → k | four_term_equation δ β γ (x ∘ conjugate_dual_list_criterion j')} := by
    rw [← hC]; show four_coordinate_relation ζ η ((![ζ, 1, 0, 0] ∘ conjugate_dual_list_criterion j) ∘ conjugate_dual_list_criterion j)
    rw [reindex_twice]; simp [four_coordinate_relation]
  obtain ⟨e1, e2⟩ := mem_regular_away_iff
  fin_cases j <;> fin_cases j' <;> simp [conjugate_dual_list_criterion, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end integral_degree_bounds

open integral_degree_bounds in
theorem integral_degree_bounds : IntegralityAndDegreeGrowthBounds := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, fermat_disjoint_exceptional⟩
  · rw [fermat_family_eq_image, (chart_fiber_inj_on hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_nth_roots hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [exceptional_family_eq_image, exceptional_chart_inj_on.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncard_nth_roots two_pos (by norm_num), ncard_nth_roots (by norm_num) (by norm_num)]
    norm_num

end w_arith.PlaneOctic_1
