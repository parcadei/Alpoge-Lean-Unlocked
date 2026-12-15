module
public import P.PeriodMatrixFactor_M88359
public import P.SubmoduleLimitModelMono_M65843

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel Finset
  multivariate_height_bound

theorem local_absolute_value_bound : absolute_value_bound_for_lift := by
  intro hB hV _ G G' h_le_8207 h_loc_4793 hMod h_loc_16392 F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨h_loc_21843, hG'⟩ := h_le_8207
  obtain ⟨hlt, -, -, hmono, h_arg_3746, hlo_156, -⟩ := hB G h_loc_21843
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ height_1 P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.sta_100 ≤ g := hS.card_le
  set X := G^[9] g with h_loc_21112
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have h_le_2397 : 10 ^ 9 ≤ X := (hlo_156 g).trans (hGX 3 (by norm_num))
  have h_ne_zero_627 : X ^ 10 ≤ G' g :=
    ((h_arg_3746 9 g X 10 le_rfl (le_trans (by norm_num) h_le_2397)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have h_le_8441 : G g ≤ X := hGX 1 (by norm_num)
  have h_le_311 : G (G g) ≤ X := hGX 2 (by norm_num)
  have h_le_4771 : G^[3] g ≤ X := hGX 3 (by norm_num)
  have lift_compatibility_1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hlo_156 g)
  have h_le_7478 : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) h_le_2397
  have h_loc_12064 : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have h_le_2621 : X ≤ G' g := h_loc_12064.trans h_ne_zero_627
  have h_le_3340 : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ h_ne_zero_627
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h_le_6531 : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans h_le_2621
  have h_loc_3050 : H ≤ G' g * (1 + H) := by nlinarith
  have h_loc_8649 : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast h_le_2621
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.optional_period_coordinate i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.period_coordinate i :=
    fun a => (hM' a a).2.1
  have spe_100 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.period_matrix_factor a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * triple_coordinate 𝓑.optional_period_coordinate i :=
    fun a b => (hM' a b).2.2.1
  have finite_prime_condition_of_max_valuation_diff : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.period_matrix_factor a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * triple_coordinate 𝓑.period_coordinate i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose pre_100 h_mem_2316 using e2
  choose bounded_projection_weight h_loc_17032 using spe_100
  choose h_arg_11212 h_arg_12542 using finite_prime_condition_of_max_valuation_diff
  have exc_101 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨h_arg_6379, h_exists_18⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨h_arg_10972, h_arg_14053⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨h_loc_11587, h_mem_2376⟩ : ∃ h_loc_11587 : Finset K, h_loc_11587 = univ.image h_arg_6379 ∪ univ.image h_arg_10972 := ⟨_, rfl⟩
  obtain ⟨Ξ, h_loc_23822⟩ : ∃ Ξ : Finset K, Ξ = (h_loc_11587 ∪ h_loc_11587.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have h_mem_1417 : ∀ u ∈ h_loc_11587, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst h_loc_23822
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have h_loc_322 : ∀ i, 𝓑.D (h_arg_6379 i) ≠ 0 → h_arg_6379 i ∈ Ξ ∧ h_arg_6379 i + 1 ∈ Ξ := fun i =>
    h_mem_1417 _ (by rw [h_mem_2376]; exact mem_union_left _ (mem_image_of_mem h_arg_6379 (mem_univ i)))
  have h_loc_17787 : ∀ i, 𝓑.D (h_arg_10972 i) ≠ 0 → h_arg_10972 i ∈ Ξ ∧ h_arg_10972 i + 1 ∈ Ξ := fun i =>
    h_mem_1417 _ (by rw [h_mem_2376]; exact mem_union_right _ (mem_image_of_mem h_arg_10972 (mem_univ i)))
  have h_le_5437 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : h_loc_11587.card ≤ 2 * (𝓑.m + 2) := by
      rw [h_mem_2376]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [h_loc_23822]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := h_loc_11587) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have h_le_422 : g ≤ G g := h_le_7478.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have hlo_118 := (h_loc_4793 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.derivation_eq hS.degree hS.height_le).2
  have hR1 := (h_loc_4793 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.derivation_eq
    ⟨hS.degree.1.trans h_le_422, fun i => (hS.degree.2 i).trans h_le_422⟩ (hS.height_le.trans hHG)).2
  have definable_coordinate_bounds : SubmoduleLimitModel F 𝓑.t y g H 𝓑.t := exists_submodule_limit_model_3 hg1 hH
  have rω : ∀ l, SubmoduleLimitModel F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.pow_zero_eq] at this
    exact submodule_limit_model_mono_1 this h_le_422 hHG
  have h_loc_22290 : SubmoduleLimitModel F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using submodule_limit_model_inv_pow (y := y) exc_101 (n := 1) hg1 hH
  have h_loc_21359 : ∀ i, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (h_arg_6379 i) := by
    subst h_exists_18
    rintro (_ | l)
    · exact submodule_limit_model_mono_1 definable_coordinate_bounds h_le_422 hHG
    · exact submodule_limit_model_mono_1 (rω l) h_le_422 hHG
  have hRI : ∀ i, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) (h_arg_10972 i) := by
    subst h_arg_14053
    rintro (_ | l)
    · exact submodule_limit_model_mono_1 h_loc_22290 h_le_422 hHG
    · exact (hlo_118 _ _ (rω l) (submodule_limit_model_inv_pow exc_101 (hS.degree_le_card_standard_monomials l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have h_loc_9208 : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast h_le_311
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast h_le_8441
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_le_3340
    push_cast at a3
    have h_loc_24386 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg h_loc_24386 hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have h_ne_zero_1126 : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ SubmoduleLimitModel F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [h_loc_23822, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ h_loc_11587, SubmoduleLimitModel F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v wed_100
      rw [h_mem_2376, mem_union, mem_image, mem_image] at wed_100
      rcases wed_100 with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [h_loc_21359 i, hRI i]
    rcases mem_union.1 hu.1 with wed_100 | wed_100
    · exact submodule_limit_model_mono_1 (hbase u wed_100) (h_le_8441.trans h_le_2621)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast h_le_8441.trans h_le_2621
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 wed_100
      exact submodule_limit_model_mono_1 ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (h_le_311.trans h_le_2621) h_loc_9208
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.sta_100 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.sta_100 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => pre_100 x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.sta_100 × 𝓑.sta_100 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          bounded_projection_weight x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.sta_100 × 𝓑.sta_100 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          h_arg_11212 x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have h_loc_21966 : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have h_mem_1752 : ∀ a l i, pre_100 a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, bounded_projection_weight a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have h_mem_2313 : ∀ a b l i, h_arg_11212 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans h_loc_3050⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.transition_compatibility _ _ _ h0
        have := hS.degree_le_card_standard_monomials x.1
        have := hS.degree_le_card_standard_monomials x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans h_loc_8649⟩
    · exact ⟨((h_mem_2316 _).1 _ _).1.trans (by omega), fun j => (((h_mem_2316 _).1 _ _).2 j).trans h_loc_8649⟩
    · exact ⟨((h_loc_17032 _ _).1 _ _).1.trans (by omega), fun j => (((h_loc_17032 _ _).1 _ _).2 j).trans h_loc_8649⟩
    · exact ⟨((h_arg_12542 _ _).1 _ _).1.trans (by omega), fun j => (((h_arg_12542 _ _).1 _ _).2 j).trans h_loc_8649⟩
  have h_loc_7353 : 𝓑.m + 1 + 1 ≤ X := by omega
  have h_le_8548 : 𝓑.m + 1 ≤ X := by omega
  have h_subset_83 : Fintype.card 𝓑.sta_100 ≤ X := by omega
  have h_loc_23755 : Q.card ≤ 5 * X ^ 6 := by
    have h_le_6370 : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have h_le_5060 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_le_6370
    have c2 : ∀ f : 𝓑.sta_100 → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.sta_100 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.sta_100 * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_le_6370
    have curve_point_vanishing_of_fiber_hypotheses : ∀ f : 𝓑.sta_100 → 𝓑.sta_100 → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.sta_100 × 𝓑.sta_100 × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.sta_100 * (Fintype.card 𝓑.sta_100 * ((𝓑.m + 1) *
            ((𝓑.m + 1 + 1) * ((𝓑.m + 1 + 1) * (𝓑.m + 1 + 1))))) ≤
            X * (X * (X * (X * (X * X)))) := by gcongr
        _ = X ^ 6 := by ring
    rw [hQ]
    have hU : ∀ s t : Finset F[X], (s ∪ t).card ≤ s.card + t.card := fun s t => card_union_le s t
    refine (hU _ _).trans ?_
    refine (Nat.add_le_add_right (hU _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _)
      _).trans ?_
    have := c2 cF
    have := c2 pre_100
    have := curve_point_vanishing_of_fiber_hypotheses bounded_projection_weight
    have := curve_point_vanishing_of_fiber_hypotheses h_arg_11212
    omega
  obtain ⟨S, h_loc_17124⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have h_le_2444 : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [h_loc_17124]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [h_loc_17124, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have h_loc_10887 : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν h_loc_19967 p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine h_loc_19967 _ ?_
      rw [h_loc_17124, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ h_ne_zero_627
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_2397 3)
    have h_loc_3245 : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      h_le_2444.trans (Nat.mul_le_mul h_loc_23755 (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, h_ne_zero_1126, hSp, ?_⟩
  intro O H' hP h_loc_25082 w
  obtain ⟨derivation_mem_2, -, h_mem_1051⟩ := hP
  have hO : point_admissibility O := (hV F K).1 O
  have h_mem_1748 : 𝓑.t ∈ O.1 := (h_mem_1051 _ (.inl rfl)).1
  have h_mem_330 : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (h_mem_1051 _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have h_loc_23334 : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (h_mem_1051 _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have h_loc_7349 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem h_mem_1748 _) (h_loc_23334 _)
  have h_mem_566 : ∀ a b, 𝓑.period_matrix_factor a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (h_loc_7349 a) (derivation_mem_2 _ (h_loc_7349 b))) (mul_mem (h_loc_7349 b) (derivation_mem_2 _ (h_loc_7349 a)))
  have h_loc_92 := h_loc_16392 F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ h_ne_zero_627
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_2397 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have h_loc_102 : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h_le_2397 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, abs_value_bound w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (value_1 O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (value_1 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (value_1 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (value_1 O (𝓑.s a)) ≤ w (value_1 O (𝓑.D u)) ∧
          w (value_1 O (𝓑.period_matrix_factor a b)) ≤ w (value_1 O (𝓑.D u)) ^ 3) := by
    intro ν hν h_loc_19967
    have h_loc_5653 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have h_loc_3257 := h_loc_10887 w ν h_loc_5653 h_loc_19967
    have h_loc_15151 := h_loc_92 ν hν (fun l l' a j => h_loc_3257 _ (h_loc_21966 l l' a) j) h_mem_1748 h_mem_330
    have h_le_1983 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases mem_base_of_mem_dvr_localizations : w (value_1 O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (h_arg_6379 i) = 𝓑.optional_period_coordinate i := by
        subst h_exists_18
        rintro (_ | l)
        · exact 𝓑.derivation_eq
        · rfl
      have hgen : ∀ i, h_arg_6379 i ∈ O.1 ∧ 𝓑.D (h_arg_6379 i) ∈ O.1 ∧
          abs_value_bound w (G^[3] g) (value_1 O (h_arg_6379 i)) (ν ^ G^[3] g) := by
        subst h_exists_18
        rintro (_ | l)
        · refine ⟨h_mem_1748, ?_, abs_value_bound_of_le_one w mem_base_of_mem_dvr_localizations lift_compatibility_1 h_le_1983⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.derivation_eq]
          exact one_mem _
        · exact ⟨h_mem_330 l, derivation_mem_2 _ (h_mem_330 l), h_loc_15151.1 mem_base_of_mem_dvr_localizations l⟩
      obtain ⟨i, h_loc_20039, h1, h2⟩ := residue_monomial_bound 𝓑 hO w hν (n := X) h_mem_1748 mem_base_of_mem_dvr_localizations (one_mem _)
        (by rw [value_one_1 hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨h_mem_330 l, h_loc_15151.1 mem_base_of_mem_dvr_localizations l⟩) h_arg_6379
        𝓑.optional_period_coordinate hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [value_one_1 hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change value_1 O 1 ≠ 0; rw [value_one_1 hO]; exact one_ne_zero⟩
        (fun i hD => h_loc_25082 _ (h_loc_322 i hD).1) h_loc_7349 h_mem_566
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, h_loc_3257 _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨bounded_projection_weight a b, fun l i => ⟨((h_loc_17032 a b).1 l i).1, h_loc_3257 _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (h_loc_17032 a b).2⟩)
      exact ⟨h_arg_6379, h_loc_322, i, h_loc_20039, h1, h2⟩
    · have h_loc_21032 : 1 < w (value_1 O 𝓑.t) := lt_of_not_ge mem_base_of_mem_dvr_localizations
      have htv : value_1 O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at h_loc_21032; linarith
      obtain ⟨h_arg_14358, h_arg_4477⟩ := value_inv_of_ne_zero hO h_mem_1748 htv
      have hxw : w (value_1 O 𝓑.t⁻¹) ≤ 1 := by
        rw [h_arg_4477, map_inv₀]
        exact inv_le_one_of_one_le₀ h_loc_21032.le
      have h_mem_1483 : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (h_mem_330 l) (pow_mem h_arg_14358 _)
      have h_mem_583 : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.derivation_eq, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ exc_101, one_pow]
      have h_loc_16709 : value_1 O (𝓑.t ^ 2) * value_1 O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← theta_eq_base_mul_eval hO (pow_mem h_mem_1748 2) (derivation_mem_2 _ h_arg_14358), h_mem_583, homogeneous_coeff_scalar_tower hO]
      have hgen : ∀ i, h_arg_10972 i ∈ O.1 ∧ 𝓑.D (h_arg_10972 i) ∈ O.1 ∧
          abs_value_bound w (G^[3] g) (value_1 O (h_arg_10972 i)) (ν ^ G^[3] g) := by
        subst h_arg_14053
        rintro (_ | l)
        · exact ⟨h_arg_14358, derivation_mem_2 _ h_arg_14358, abs_value_bound_of_le_one w hxw lift_compatibility_1 h_le_1983⟩
        · exact ⟨h_mem_1483 l, derivation_mem_2 _ (h_mem_1483 l), h_loc_15151.2 h_loc_21032.le l⟩
      have wed_100 : ∀ i, 𝓑.period_coordinate i ∈ O.1 ∧
          w (value_1 O (𝓑.period_coordinate i)) = w (value_1 O (𝓑.t ^ 2)) * w (value_1 O (𝓑.D (h_arg_10972 i))) := by
        subst h_arg_14053
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (value_1 O 1) = w (value_1 O (𝓑.t ^ 2)) * w (value_1 O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, h_loc_16709, value_one_1 hO]
          simp
        · refine ⟨mul_mem (pow_mem h_mem_1748 2) (derivation_mem_2 _ (h_mem_1483 l)), ?_⟩
          change w (value_1 O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (value_1 O (𝓑.t ^ 2)) * w (value_1 O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [theta_eq_base_mul_eval hO (pow_mem h_mem_1748 2) (derivation_mem_2 _ (h_mem_1483 l)), map_mul]
      have hpos : ∃ i, value_1 O (𝓑.D (h_arg_10972 i)) ≠ 0 := ⟨none, by
        subst h_arg_14053
        change value_1 O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at h_loc_16709
        norm_num at h_loc_16709⟩
      obtain ⟨i, h_loc_20039, h1, h2⟩ := residue_monomial_bound 𝓑 hO w hν (n := X) h_arg_14358 hxw (pow_mem h_mem_1748 2)
        (by rw [theta_evaluation_formula hO h_mem_1748]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨h_mem_1483 l, h_loc_15151.2 h_loc_21032.le l⟩) h_arg_10972 𝓑.period_coordinate hgen wed_100 hpos
        (fun i hD => h_loc_25082 _ (h_loc_17787 i hD).1) h_loc_7349 h_mem_566
        (fun a => ⟨pre_100 a, fun l i => ⟨((h_mem_2316 a).1 l i).1, h_loc_3257 _ (h_mem_1752 a l i)⟩, (h_mem_2316 a).2⟩)
        (fun a b => ⟨h_arg_11212 a b, fun l i => ⟨((h_arg_12542 a b).1 l i).1, h_loc_3257 _ (h_mem_2313 a b l i)⟩,
          by rw [← pow_mul]; exact (h_arg_12542 a b).2⟩)
      exact ⟨h_arg_10972, h_loc_17787, i, h_loc_20039, h1, h2⟩
  refine ⟨fun ν hν h_loc_19967 => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, h_loc_20039, h1, -⟩ := hsplit ν hν h_loc_19967
    refine ⟨gen i, (hmem i h_loc_20039).1, fun a => abs_value_bound_mono w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν parabolic_lie_automorphism_exp_of_nilpotent_ad) (w.nonneg _)
  · obtain ⟨gen, hmem, i, h_loc_20039, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i h_loc_20039).1, (hmem i h_loc_20039).2]

end Corollaries_1.Curves_1
