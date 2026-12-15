import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace exists_common_maximizer

theorem choose_eq_of_iff {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section intermediate_field_place_condition_2
variable {F : Type} [Field F]

theorem mem_generated_set_mono {N M : ℕ} {L : List F} (h : N ≤ M) : bounded_multi_indices N L ⊆ bounded_multi_indices M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem mem_bounded_multi_indices_one {L : List F} {x : F} (hx : x ∈ L) : x ∈ bounded_multi_indices 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem one_mem_bounded_multi_indices {L : List F} (N : ℕ) : (1 : F) ∈ bounded_multi_indices N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem bounded_indices_inv_mem {N : ℕ} {L : List F} {g : F} (hg : g ∈ bounded_multi_indices N L) : g⁻¹ ∈ bounded_multi_indices N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem bounded_indices_mul_mem {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ bounded_multi_indices N L)
    (hh : h ∈ bounded_multi_indices M L) (h0 : g * h ≠ 0) : g * h ∈ bounded_multi_indices (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', lie_bracket_eq_zero_of_ne, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have log_height_linear_family := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := lie_bracket_eq_zero_of_ne i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra eva_108
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ eva_108])
      have h2 : e' i = 0 := by
        by_contra eva_108
        exact log_height_linear_family i (Finset.mem_univ _) (by rw [hL, zero_zpow _ eva_108])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end intermediate_field_place_condition_2

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def SubmoduleLimitModel (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ bounded_multi_indices N (exists_finite_bihomogeneous_relations D δ a ζ), f w = w g ∧ f w' = w' g

def GaloisRigidEquations (b : Fin 4 → F) : Prop := ∃ k i, b = tra_100 k (pro_100 ζ i a)

variable {D w w' δ a ζ}

theorem wronskian_self_1 (b : Fin 4 → F) (i : Fin 4) : exi_101 D b i i = 0 := by simp [exi_101]

theorem wronskian_mem_relation_set (i j : Fin 4) : exi_101 D a i j ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
  simp only [exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem coordinate_mem_relations (j : Fin 4) : a j ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
  simp only [exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem two_mem_relations : (2 : F) ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
  simp [exists_finite_bihomogeneous_relations]

theorem transformed_coordinates_mem {b : Fin 4 → F} (hb : GaloisRigidEquations a ζ b) : ∀ x ∈
    ([loc_100 b, valuation_center_1 D δ b, gro_100 D δ b, dis_108 D δ b, dis_108 D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (m768693 D δ b)), x ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold exists_finite_bihomogeneous_relations
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem zero_section_action {N : ℕ} (hN : 1 ≤ N) : SubmoduleLimitModel D w w' δ a ζ N fun _ => 0 :=
  ⟨exi_101 D a 0 0, mem_generated_set_mono hN (mem_bounded_multi_indices_one (wronskian_mem_relation_set 0 0)), by simp [wronskian_self_1],
    by simp [wronskian_self_1]⟩

theorem exists_submodule_limit_model_1 (N : ℕ) : SubmoduleLimitModel D w w' δ a ζ N fun _ => 1 :=
  ⟨1, one_mem_bounded_multi_indices N, by simp, by simp⟩

theorem submodule_limit_model_mono_1 {N M : ℕ} {f : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f) (h : N ≤ M) :
    SubmoduleLimitModel D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, mem_generated_set_mono h hg, h1, h2⟩

theorem submodule_limit_of_mem {x : F} (hx : x ∈ exists_finite_bihomogeneous_relations D δ a ζ) : SubmoduleLimitModel D w w' δ a ζ 1 fun v => v x :=
  ⟨x, mem_bounded_multi_indices_one hx, rfl, rfl⟩

theorem submodule_limit_model_mul {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hN : 1 ≤ N) : SubmoduleLimitModel D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_loc_19995, h_loc_9570⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := zero_section_action (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, h_loc_19995, ← Valuation.map_mul, h0, Valuation.map_zero]; exact map_zeta_ratio_inv_action
    · show f w' * h w' = w' z
      rw [e2, h_loc_9570, ← Valuation.map_mul, h0, Valuation.map_zero]; exact determinant_product_equations_of_fintype
  · exact ⟨g * g', bounded_indices_mul_mem hg hg' h0, by simp only [e1, h_loc_19995, Valuation.map_mul],
      by simp only [e2, h_loc_9570, Valuation.map_mul]⟩

theorem submodule_limit_model_inv_1 {N : ℕ} {f : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f) :
    SubmoduleLimitModel D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, bounded_indices_inv_mem hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem limit_model_div {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hN : 1 ≤ N) : SubmoduleLimitModel D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using submodule_limit_model_mul hf (submodule_limit_model_inv_1 hh) hN

theorem submodule_limit_model_pow {N : ℕ} {f : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : SubmoduleLimitModel D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := submodule_limit_model_mul ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem limit_model_ite {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) : SubmoduleLimitModel D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, mem_generated_set_mono (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, mem_generated_set_mono (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem val_185 (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem derivation_eighth_root_neg_one [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def exists_integral_regular_representation : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem transform_quadruple_apply_1 (k j : Fin 4) (x : Fin 4 → F) : tra_100 k x j = x (exists_integral_regular_representation k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem regular_representation_comp (k k' j : Fin 4) : exists_integral_regular_representation k' (exists_integral_regular_representation k j) = exists_integral_regular_representation (exists_integral_regular_representation k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem exists_projective_coordinate_factor (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ pro_100 ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem valuation_wronskian_unit_smul [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨derivation_eighth_root_neg_one hζ, val_185 hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem rigid_equations_transform {b : Fin 4 → F} (hb : GaloisRigidEquations a ζ b) (k : Fin 4) : GaloisRigidEquations a ζ (tra_100 k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨exists_integral_regular_representation k' k, i, funext fun j => by simp only [transform_quadruple_apply_1, regular_representation_comp]⟩

theorem galois_rigid_refl : GaloisRigidEquations a ζ a := ⟨0, 0, rfl⟩

theorem galois_rigid_equations_twist (q : Fin 3 × Bool) : GaloisRigidEquations a ζ (exi_103 a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem exists_matching_coordinate_valuation (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : GaloisRigidEquations a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := exists_projective_coordinate_factor (a := a) (ζ := ζ) i (exists_integral_regular_representation k j)
  refine ⟨sf i (exists_integral_regular_representation k j), fun v => ?_⟩
  rw [transform_quadruple_apply_1, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [val_185 hζ v, one_mul]

theorem exists_matching_wronskian_valuation [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : GaloisRigidEquations a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (exi_101 D b i j) = v (exi_101 D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := exists_projective_coordinate_factor (a := a) (ζ := ζ) l (exists_integral_regular_representation k i)
  obtain ⟨c2, nor_101, e2⟩ := exists_projective_coordinate_factor (a := a) (ζ := ζ) l (exists_integral_regular_representation k j)
  refine ⟨sf l (exists_integral_regular_representation k i), sf l (exists_integral_regular_representation k j), fun v => ?_⟩
  simp only [exi_101, transform_quadruple_apply_1, e1, e2]
  exact valuation_wronskian_unit_smul hζ hc1 nor_101 _ _ v

end Zeta

section separates_subsets
variable (H : ∀ g ∈ valuation_monomial_lt_comparison D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem power_series_map_of_derivations {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', h_loc_19995, h_loc_9570⟩ := hh
  rw [e1, e2, h_loc_19995, h_loc_9570]
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v wed_100 =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm wed_100 zero_le'))
  by_cases h_loc_23187 : g' = 0
  · simp only [h_loc_23187, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ bounded_multi_indices 200 (exists_finite_bihomogeneous_relations D δ a ζ) :=
    mem_generated_set_mono hNM (bounded_indices_mul_mem hg (bounded_indices_inv_mem hg') (mul_ne_zero h0 (inv_ne_zero h_loc_23187)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 h_loc_23187
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 h_loc_23187
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem limit_model_lt_iff {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, power_series_map_of_derivations H hh hf (by omega)]

theorem model_eq_iff_eq_at_other_valuation {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, power_series_map_of_derivations H hf hh hNM, power_series_map_of_derivations H hh hf (by omega)]

theorem submodule_limit_max {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    SubmoduleLimitModel D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := power_series_map_of_derivations H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, mem_generated_set_mono (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, mem_generated_set_mono (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem submodule_limit_model_min {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : SubmoduleLimitModel D w w' δ a ζ N f)
    (hh : SubmoduleLimitModel D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    SubmoduleLimitModel D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := power_series_map_of_derivations H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, mem_generated_set_mono (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, mem_generated_set_mono (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem limit_model_finset_sup {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, SubmoduleLimitModel D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    SubmoduleLimitModel D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have h_loc_1735 : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (power_series_map_of_derivations H (hf i) (hf i0) hN).1 (mul_vec_mem_kernel i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => mul_vec_mem_kernel i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => h_loc_1735 i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end separates_subsets

section AnalyticLocalSection
variable [CharZero F] (H : ∀ g ∈ valuation_monomial_lt_comparison D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem limit_model_two : SubmoduleLimitModel D w w' δ a ζ 1 fun v => v 2 := submodule_limit_of_mem two_mem_relations

theorem limit_model_four : SubmoduleLimitModel D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := submodule_limit_model_pow (limit_model_two (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : GaloisRigidEquations a ζ b)
include H hζ hb

theorem limit_model_coordinate (j : Fin 4) : SubmoduleLimitModel D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := exists_matching_coordinate_valuation hζ hb j
  exact ⟨a j', mem_bounded_multi_indices_one (coordinate_mem_relations j'), hj w, hj w'⟩

theorem limit_model_minor (i j : Fin 4) : SubmoduleLimitModel D w w' δ a ζ 1 fun v => v (exi_101 D b i j) := by
  obtain ⟨i', j', hj⟩ := exists_matching_wronskian_valuation (D := D) hζ hb i j
  exact ⟨exi_101 D a i' j', mem_bounded_multi_indices_one (wronskian_mem_relation_set i' j'), hj w, hj w'⟩

theorem tuple_max_limit_model : SubmoduleLimitModel D w w' δ a ζ 1 fun v => n746359 v b :=
  limit_model_finset_sup H (fun i v => v (b i)) (fun i => limit_model_coordinate H hζ hb i) (by norm_num)

theorem quadratic_limit_model : SubmoduleLimitModel D w w' δ a ζ 2 fun v => e721402 v b :=
  submodule_limit_model_mono_1 (limit_model_div (submodule_limit_max H (limit_model_coordinate H hζ hb 0) (limit_model_coordinate H hζ hb 1) (by norm_num))
    (tuple_max_limit_model H hζ hb) (by norm_num)) (by norm_num)

theorem exists_submodule_limit_model : SubmoduleLimitModel D w w' δ a ζ 9 fun v => o097893 v b :=
  submodule_limit_model_mono_1 (limit_model_div (submodule_limit_of_mem (transformed_coordinates_mem hb _ (by simp)))
    (submodule_limit_model_pow (tuple_max_limit_model H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem limit_model_factorial_bound : SubmoduleLimitModel D w w' δ a ζ 3 fun v => exists_factorial_unit_bound D v b :=
  submodule_limit_model_mono_1 (limit_model_div (limit_model_minor H hζ hb 0 1) (submodule_limit_model_pow (tuple_max_limit_model H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem balancing_value_model (k : Fin 4) : SubmoduleLimitModel D w w' δ a ζ 4 fun v => exi_136 D v δ b k :=
  submodule_limit_model_mono_1 (limit_model_div (submodule_limit_of_mem (transformed_coordinates_mem hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (submodule_limit_model_pow (tuple_max_limit_model H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem limit_model_reciprocal_evaluation : SubmoduleLimitModel D w w' δ a ζ 4 fun v => wei_130 D v δ b :=
  limit_model_finset_sup H (fun k v => exi_136 D v δ b k) (fun k => balancing_value_model H hζ hb k) (by norm_num)

theorem limit_model_three : SubmoduleLimitModel D w w' δ a ζ 3 fun v => f670928 D v b :=
  submodule_limit_model_mono_1 (limit_model_div (limit_model_finset_sup H (fun (q : Fin 4 × Fin 4) v => v (exi_101 D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => limit_model_minor H hζ hb q.1 q.2) (by norm_num))
    (submodule_limit_model_pow (tuple_max_limit_model H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem limit_model_pair_height : SubmoduleLimitModel D w w' δ a ζ 3 fun v => o153732 D v b :=
  submodule_limit_model_mono_1 (limit_model_div (submodule_limit_max H (limit_model_minor H hζ hb 0 1) (limit_model_minor H hζ hb 2 3) (by norm_num))
    (submodule_limit_model_pow (tuple_max_limit_model H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem limit_model_block_height : SubmoduleLimitModel D w w' δ a ζ 2 fun v => scaled_from_cols_weight_le v b :=
  submodule_limit_model_mono_1 (limit_model_div (submodule_limit_model_min H
    (submodule_limit_max H (limit_model_coordinate H hζ hb 0) (limit_model_coordinate H hζ hb 1) (by norm_num))
    (submodule_limit_max H (limit_model_coordinate H hζ hb 2) (limit_model_coordinate H hζ hb 3) (by norm_num)) (by norm_num))
    (tuple_max_limit_model H hζ hb) (by norm_num)) (by norm_num)

theorem submodule_limit_model_height : SubmoduleLimitModel D w w' δ a ζ 56 fun v => p531163 D v b :=
  submodule_limit_model_mono_1 (limit_model_div
    (submodule_limit_model_mul (submodule_limit_model_pow (limit_model_three H hζ hb) (by norm_num) 3) (submodule_limit_model_pow (exists_submodule_limit_model H hζ hb) (by norm_num) 1)
      (by norm_num))
    (submodule_limit_model_mul (submodule_limit_model_pow (quadratic_limit_model H hζ hb) (by norm_num) 3)
      (submodule_limit_max H (exists_submodule_limit_model H hζ hb) (submodule_limit_model_mul limit_model_four (submodule_limit_model_pow (quadratic_limit_model H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem limit_model_distinguished_value : SubmoduleLimitModel D w w' δ a ζ 56 fun v => distinguished_value_1 D v δ b :=
  submodule_limit_model_mono_1 (submodule_limit_max H
    (submodule_limit_max H (submodule_limit_model_pow (submodule_limit_model_mul (limit_model_pair_height H hζ hb) (limit_model_three H hζ hb) (by norm_num)) (by norm_num) 1)
      (submodule_limit_model_height H hζ hb) (by norm_num))
    (limit_model_ite (fun v => o097893 v b < e721402 v b ^ 8)
      (limit_model_lt_iff H (exists_submodule_limit_model H hζ hb) (submodule_limit_model_pow (quadratic_limit_model H hζ hb) (by norm_num) 7) (by norm_num))
      (submodule_limit_model_pow (submodule_limit_of_mem (transformed_coordinates_mem hb _ (by simp))) le_rfl 1) (zero_section_action le_rfl))
    (by norm_num)) (by norm_num)

theorem submodule_limit_model_unit_bound : SubmoduleLimitModel D w w' δ a ζ 2 fun v => val_173 D v δ b :=
  submodule_limit_model_mono_1 (submodule_limit_model_mul (tuple_max_limit_model H hζ hb)
    (limit_model_ite (fun v => v (b 0) = n746359 v b)
      (model_eq_iff_eq_at_other_valuation H (limit_model_coordinate H hζ hb 0) (tuple_max_limit_model H hζ hb) (by norm_num))
      (submodule_limit_of_mem (transformed_coordinates_mem hb _ (by simp)))
      (limit_model_ite (fun v => v (b 2) = n746359 v b)
        (model_eq_iff_eq_at_other_valuation H (limit_model_coordinate H hζ hb 2) (tuple_max_limit_model H hζ hb) (by norm_num))
        (submodule_limit_of_mem (transformed_coordinates_mem hb _ (by simp))) (submodule_limit_of_mem (transformed_coordinates_mem hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem distinguished_value_model : SubmoduleLimitModel D w w' δ a ζ 2 fun v => dis_105 D v δ b :=
  limit_model_finset_sup H (fun k v => val_173 D v δ (tra_100 k b)) (fun k => submodule_limit_model_unit_bound H hζ (rigid_equations_transform hb k))
    (by norm_num)

theorem submodule_limit_model_threshold : SubmoduleLimitModel D w w' δ a ζ 6 fun v => valuation_threshold D v δ b :=
  submodule_limit_model_mono_1 (limit_model_ite (fun v => distinguished_value_1 D v δ b ≤ (v 2 * (e721402 v b * f670928 D v b) ^ 2) ^ 2)
    (power_series_map_of_derivations H (limit_model_distinguished_value H hζ hb) (submodule_limit_model_pow (submodule_limit_model_mul limit_model_two (submodule_limit_model_pow (submodule_limit_model_mul (quadratic_limit_model H hζ hb)
      (limit_model_three H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (submodule_limit_model_mul (limit_model_pair_height H hζ hb) (limit_model_three H hζ hb) (by norm_num)) (distinguished_value_model H hζ hb)) (by norm_num)

theorem measure_regular_on_iff : measure_regular_on D w δ b ↔ measure_regular_on D w' δ b := by
  have e1 := limit_model_lt_iff H (quadratic_limit_model H hζ hb) (exists_submodule_limit_model_1 1) (by norm_num)
  have hac : GaloisRigidEquations a ζ (exi_116 b) := rigid_equations_transform hb 2
  unfold measure_regular_on
  by_cases h : e721402 w b < 1
  · have h' : e721402 w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (limit_model_lt_iff H (limit_model_factorial_bound H hζ hb) (submodule_limit_model_mul (quadratic_limit_model H hζ hb) (limit_model_three H hζ hb) (by norm_num))
        (by norm_num))
      (limit_model_lt_iff H (balancing_value_model H hζ hb 2) (submodule_limit_model_mul (quadratic_limit_model H hζ hb) (limit_model_three H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ e721402 w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (model_eq_iff_eq_at_other_valuation H (quadratic_limit_model H hζ hac) (exists_submodule_limit_model_1 1) (by norm_num))
      (and_congr (limit_model_lt_iff H (exists_submodule_limit_model H hζ hb) (exists_submodule_limit_model_1 1) (by norm_num))
        (and_congr (limit_model_lt_iff H (limit_model_pair_height H hζ hb) (limit_model_three H hζ hb) (by norm_num))
          (limit_model_lt_iff H (limit_model_reciprocal_evaluation H hζ hb) (limit_model_three H hζ hb) (by norm_num))))

theorem generator_bound_iff_product_le : SquareCornerBounds w b ↔ SquareCornerBounds w' b :=
  limit_model_lt_iff H (exists_submodule_limit_model H hζ hb) (submodule_limit_model_mul limit_model_four (submodule_limit_model_pow (limit_model_block_height H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end AnalyticLocalSection

end Rep

end exists_common_maximizer

open exists_common_maximizer

theorem exists_common_maximizer : com_104 := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, GaloisRigidEquations a ζ (exi_103 a ζ q) := galois_rigid_equations_twist
  have hR : ∀ q, measure_regular_on D w δ (exi_103 a ζ q) ↔ measure_regular_on D w' δ (exi_103 a ζ q) := fun q => measure_regular_on_iff H hζ (hch q)
  have hE : ∀ q, e721402 w (exi_103 a ζ q) < 1 ↔ e721402 w' (exi_103 a ζ q) < 1 := fun q =>
    limit_model_lt_iff H (quadratic_limit_model H hζ (hch q)) (exists_submodule_limit_model_1 1) (by norm_num)
  have hxi : SubmoduleLimitModel D w w' δ a ζ 200 fun v => valuation_parameter_1 D v δ a ζ := by
    by_cases h1 : ∃ q, measure_regular_on D w δ (exi_103 a ζ q)
    · have h_loc_21736 : ∃ q, measure_regular_on D w' δ (exi_103 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_loc_21736.choose := choose_eq_of_iff hR h1 h_loc_21736
      obtain ⟨g, hg, e1, e2⟩ := limit_model_distinguished_value H hζ (hch h1.choose)
      refine ⟨g, mem_generated_set_mono (by norm_num) hg, ?_, ?_⟩
      · show valuation_parameter_1 D w δ a ζ = w g
        rw [valuation_parameter_1, dif_pos h1]; exact e1
      · show valuation_parameter_1 D w' δ a ζ = w' g
        rw [valuation_parameter_1, dif_pos h_loc_21736, ← hc]; exact e2
    · have h_loc_21736 : ¬ ∃ q, measure_regular_on D w' δ (exi_103 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, e721402 w (exi_103 a ζ q) < 1
      · have h2' : ∃ q, e721402 w' (exi_103 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := choose_eq_of_iff hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := submodule_limit_model_pow (submodule_limit_max H
          (submodule_limit_model_mul (limit_model_factorial_bound H hζ (hch h2.choose)) (limit_model_three H hζ galois_rigid_refl) (by norm_num))
          (submodule_limit_model_pow (balancing_value_model H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, mem_generated_set_mono (by norm_num) hg, ?_, ?_⟩
        · show valuation_parameter_1 D w δ a ζ = w g
          rw [valuation_parameter_1, dif_neg h1, dif_pos h2]; exact e1
        · show valuation_parameter_1 D w' δ a ζ = w' g
          rw [valuation_parameter_1, dif_neg h_loc_21736, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, e721402 w' (exi_103 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := submodule_limit_model_pow (submodule_limit_max H (limit_model_three H hζ galois_rigid_refl)
          (limit_model_reciprocal_evaluation H hζ galois_rigid_refl) (by norm_num)) (by norm_num) 3
        refine ⟨g, mem_generated_set_mono (by norm_num) hg, ?_, ?_⟩
        · show valuation_parameter_1 D w δ a ζ = w g
          rw [valuation_parameter_1, dif_neg h1, dif_neg h2]; exact e1
        · show valuation_parameter_1 D w' δ a ζ = w' g
          rw [valuation_parameter_1, dif_neg h_loc_21736, dif_neg h2']; exact e2
  have smo_100 : SubmoduleLimitModel D w w' δ a ζ 200 fun v => zpow_mul_mem_padic_int_iff D v δ a ζ := by
    by_cases h1 : ∃ q, measure_regular_on D w δ (exi_103 a ζ q)
    · have h_loc_21736 : ∃ q, measure_regular_on D w' δ (exi_103 a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = h_loc_21736.choose := choose_eq_of_iff hR h1 h_loc_21736
      obtain ⟨g, hg, e1, e2⟩ := submodule_limit_model_threshold H hζ (hch h1.choose)
      refine ⟨g, mem_generated_set_mono (by norm_num) hg, ?_, ?_⟩
      · show zpow_mul_mem_padic_int_iff D w δ a ζ = w g
        rw [zpow_mul_mem_padic_int_iff, dif_pos h1]; exact e1
      · show zpow_mul_mem_padic_int_iff D w' δ a ζ = w' g
        rw [zpow_mul_mem_padic_int_iff, dif_pos h_loc_21736, ← hc]; exact e2
    · have h_loc_21736 : ¬ ∃ q, measure_regular_on D w' δ (exi_103 a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, e721402 w (exi_103 a ζ q) < 1
      · have h2' : ∃ q, e721402 w' (exi_103 a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := choose_eq_of_iff hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := distinguished_value_model H hζ (hch h2.choose)
        refine ⟨g, mem_generated_set_mono (by norm_num) hg, ?_, ?_⟩
        · show zpow_mul_mem_padic_int_iff D w δ a ζ = w g
          rw [zpow_mul_mem_padic_int_iff, dif_neg h1, dif_pos h2]; exact e1
        · show zpow_mul_mem_padic_int_iff D w' δ a ζ = w' g
          rw [zpow_mul_mem_padic_int_iff, dif_neg h_loc_21736, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, e721402 w' (exi_103 a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := distinguished_value_model H hζ galois_rigid_refl
        refine ⟨g, mem_generated_set_mono (by norm_num) hg, ?_, ?_⟩
        · show zpow_mul_mem_padic_int_iff D w δ a ζ = w g
          rw [zpow_mul_mem_padic_int_iff, dif_neg h1, dif_neg h2]; exact e1
        · show zpow_mul_mem_padic_int_iff D w' δ a ζ = w' g
          rw [zpow_mul_mem_padic_int_iff, dif_neg h_loc_21736, dif_neg h2']; exact e2
  have hep : SubmoduleLimitModel D w w' δ a ζ 200 fun v => f670928 D v a := submodule_limit_model_mono_1 (limit_model_three H hζ galois_rigid_refl) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, generator_bound_iff_product_le H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, smo_100, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [submodule_limit_model_mono_1 (quadratic_limit_model H hζ (hch q)) (by norm_num),
      submodule_limit_model_mono_1 (limit_model_block_height H hζ (hch q)) (by norm_num),
      submodule_limit_model_mono_1 (limit_model_pair_height H hζ (hch q)) (by norm_num), submodule_limit_model_mono_1 (exists_submodule_limit_model H hζ (hch q)) (by norm_num)]

end w_arith.ExtValProp
