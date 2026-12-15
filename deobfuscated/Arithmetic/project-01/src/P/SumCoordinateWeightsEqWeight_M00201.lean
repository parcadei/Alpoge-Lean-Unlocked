import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace mv_polynomial_identity

theorem sum_coordinate_weights_eq_weight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : Mat_100 dep) :
    ∑ l, exists_ring_maps_with_nilpotent_images p b l = Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) b := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem weighted_sum_le_index {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (I : Mat_100 fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, exists_ring_maps_with_nilpotent_images p I l ≤ index p m Γ I := by
  rw [sum_coordinate_weights_eq_weight]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))


theorem projective_condition_of_bound {s r : ℕ} {φ : Type} (P : SplitIndexSystem s r φ) {p m W T θ g : ℕ} (hnum : P.RankLevelSizeBounds W T θ g)
    (I : Mat_100 fun _ : Fin (s + r) => m + 1) (hN : ∑ k, exists_ring_maps_with_nilpotent_images p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.indexed_coordinate_family_condition p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold SplitIndexSystem.indexed_coordinate_family_condition
  by_cases h1 : ∃ k, T * p ^ m ≤ exists_ring_maps_with_nilpotent_images p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val, exists_ring_maps_with_nilpotent_images p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have h_loc_21316 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← h_loc_21316, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, exists_ring_maps_with_nilpotent_images p I k + ∑ k ∈ U, exists_ring_maps_with_nilpotent_images p I k = ∑ k, exists_ring_maps_with_nilpotent_images p I k := by
    rw [h_loc_21316, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (exists_ring_maps_with_nilpotent_images p I k : ℤ)) with h_loc_21112
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (exists_ring_maps_with_nilpotent_images p I k : ℤ) := by
    rw [h_loc_21112, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have h_loc_866 : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, exists_ring_maps_with_nilpotent_images p I k : ℕ) : ℤ) + ((∑ k ∈ U, exists_ring_maps_with_nilpotent_images p I k : ℕ) : ℤ) = ((∑ k, exists_ring_maps_with_nilpotent_images p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, exists_ring_maps_with_nilpotent_images p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have spe_100 : ((∑ k, exists_ring_maps_with_nilpotent_images p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 spe_100
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * exists_ring_maps_with_nilpotent_images p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (exists_ring_maps_with_nilpotent_images p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have hei_109 : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (exists_ring_maps_with_nilpotent_images p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (exists_ring_maps_with_nilpotent_images p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (exists_ring_maps_with_nilpotent_images p I k : ℤ)) := by rw [h_loc_21112, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (exists_ring_maps_with_nilpotent_images p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have tan_101 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left h_loc_866 ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) tan_101
  zify
  push_cast at hG' hsum hei_109 ⊢
  rw [hsum]
  linarith

theorem sum_refinements_of_index_lt {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = polynomial_complexity_bound_6 m D n) (hθ : θ' ≤ generated_degree_bound m D n) (I : Mat_100 fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, exists_ring_maps_with_nilpotent_images p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, polynomial_complexity_bound_6, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : generated_degree_bound m D n = Γ * (E + 1) := by rw [generated_degree_bound, hΓ]
      omega
    have h_loc_25132 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, polynomial_complexity_bound_6]
    rw [hG]
    refine h0.trans ?_
    rw [h_loc_25132]
    nlinarith
  have h1 := weighted_sum_le_index (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, exists_ring_maps_with_nilpotent_images p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, exists_ring_maps_with_nilpotent_images p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem four_dimensional_moment_bound {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2) (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end mv_polynomial_identity

open mv_polynomial_identity in
theorem mv_polynomial_identity_holds : mv_polynomial_identity := by
  intro special_linear h_loc_6968 h_loc_7295 h_loc_7224 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk h_loc_5765 I hI
  have hjs : P.j₁ ≤ s := hC.deg_101.2.1
  obtain ⟨M, -, h_loc_15807, h_arg_9504⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have h_loc_22111 : P.indexed_block_matrix z P.j₁ * M = 1 := h_loc_15807
  have h_le_6363 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, polynomial_complexity_bound_6]; omega
  obtain ⟨valuation_intertwining_error_le, h_loc_10337, exi_115⟩ := h_loc_6968 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have h_loc_20222 : (shift p m z.x Q).coeff I = (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z P.j₁ * M) Q).coeff I := by
    rw [h_loc_22111, h_loc_7295]
  rw [h_loc_20222, (exi_115 S M I).1 _ z.x (P.indexed_block_matrix z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : valuation_intertwining_error_le I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := h_loc_10337 I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (map_of_equiv_add_smul p m z.x (P.indexed_block_matrix z P.j₁) Q).coeff I' ∈ 𝔅 :=
    h_loc_5765 ⟨I', hI', projective_condition_of_bound P hC.deg_101 I' (sum_refinements_of_index_lt hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have h_le_7727 : ∑ l, exists_ring_maps_with_nilpotent_images p I l ≤ (θ' + 1) * p ^ m := by
    have := weighted_sum_le_index (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : valuation_intertwining_error_le I' I ∈ weight_filtration_1 p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine h_loc_7224 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (valuation_intertwining_error_le I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, hlo_166, -⟩ := h_loc_10337 I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [hlo_166] using h_le_7727
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (valuation_intertwining_error_le I' I) ∈
      witt_evaluation_submodule p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (special_linear p K (m + 1) η S w).2.2.2.2.2.2.2 _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => h_arg_9504 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast four_dimensional_moment_bound (by omega)
  exact Submodule.mul_mem_mul hmem ((special_linear p K (m + 1) η S w).1 hle hJ2)

end w_arith.FixedDegree_1
