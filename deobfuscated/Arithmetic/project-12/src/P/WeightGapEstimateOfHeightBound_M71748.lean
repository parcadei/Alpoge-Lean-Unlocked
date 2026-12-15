import P.SeparatingFormFamily_M29179

noncomputable section

namespace w_arith.distance_configuration_condition

open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1
open Equiv

namespace FiniteValuationSet

theorem log_value_mono_of_ne_zero {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold eta_100
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem le_of_multiplier_le_1 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : sum_109 x = 0)
    (hy0 : sum_109 y = 0) (h : eta_100 x ≤ eta_100 y) : x ≤ y := by
  unfold eta_100 at h
  unfold sum_109 at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem direction_zero_iff {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.wei_121 g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem weight_bound_mono {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.wei_121 g ≤ S.wei_121 h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply le_of_multiplier_le_1 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.sum_compl_eq_zero_1 g) (S.sum_compl_eq_zero_1 h)
  rw [← S.size d g, ← S.size d h]
  exact log_value_mono_of_ne_zero hgd hgh

theorem valuation_eq_of_direction_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.wei_121 g = S.wei_121 h :=
  le_antisymm (weight_bound_mono S d hgh.le) (weight_bound_mono S d hgh.ge)

namespace weight_gap_estimate_of_height_bound

theorem eq_of_ord_zero_log_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : sum_109 x = 0)
    (hy0 : sum_109 y = 0) (h : eta_100 x = eta_100 y) : x = y :=
  le_antisymm (le_of_multiplier_le_1 hx hy hx0 hy0 h.le)
    (le_of_multiplier_le_1 hy hx hy0 hx0 h.ge)

theorem base_comparisons : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u ∧
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u ≠ 0 := by
  intro G NoetherianSetSystem K F _ _ _ _ _ D u hme_100 h_loc_14065 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have is_unit_of_matrix_base_change : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← is_unit_of_matrix_base_change]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have eval2_smul_of_is_homogeneous : (C.S y).wei_121 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have exists_norm_reduction : (C.S y).w d 2 = (C.S y).wei_121 2 := by
    refine eq_of_ord_zero_log_eq ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).sum_compl_eq_zero_1 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [is_unit_of_matrix_base_change] at this
  have h_lt_148 : (C.S y).w d 2 < 1 := exists_norm_reduction ▸ eval2_smul_of_is_homogeneous
  obtain ⟨t, hBt, -⟩ := C.empty_set_condition y
  obtain ⟨q0, tan_101⟩ := G.1.1.1 K F D u hme_100 (C.S y).wei_121 (C.S y).δ0 t eval2_smul_of_is_homogeneous (C.S y).mul_vec_projection hBt.1
  have hlo_118 := (G.1.2.1 K F D u hme_100 (C.S y).wei_121 (C.S y).δ0 q0 eval2_smul_of_is_homogeneous (C.S y).mul_vec_projection tan_101).1
  have h_loc_13445 := (G.1.2.1 K F D u hme_100 ((C.S y).w d) ((C.S y).δ d) (C.q y d) h_lt_148 ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u hme_100 (C.S y) q0 (C.q y) ⟨t, hBt⟩ tan_101 (C.frob y) d
  have hodd : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (NoetherianSetSystem K F D u hme_100 h_loc_14065 B hB C).1.2 y |>.1 d
  have representation_eq_blocks : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u hme_100 (C.S y).wei_121 (C.S y).wei_121 (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).sum_compl_eq_zero_1 g
  exact ⟨eq_of_ord_zero_log_eq h_loc_13445 hlo_118 hodd representation_eq_blocks hlg, hlo_118⟩

theorem generic_fiber_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, hij⟩ := h.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem value_coordinates_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a * b) = eta_100 a + eta_100 b ∧ sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold eta_100 sum_109
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem nonempty_dir_of_parameter {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {t : F} (ht : place_parameter_condition S.wei_121 t) : Nonempty S.Dir := by
  by_contra eva_108
  rw [not_nonempty_iff] at eva_108
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => eva_108.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have h_loc_8932 : S.wei_121 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.wei_121 (algebraMap K F c) * S.wei_121 (t / algebraMap K F c - algebraMap K F c') <
      S.wei_121 (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 h_loc_8932) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem relative_value_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : exists_fixed_tripotent_of_idempotent w v (a + b) ≤ max (exists_fixed_tripotent_of_idempotent w v a) (exists_fixed_tripotent_of_idempotent w v b) := by
  have key : ∀ x y : F, w x ≤ w y → exists_fixed_tripotent_of_idempotent w v x ≤ exists_fixed_tripotent_of_idempotent w v y := by
    intro x y h
    unfold exists_fixed_tripotent_of_idempotent
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem base_value_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {R : Γ} (hR : sum_109 R = 0) (hlo_118 : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.wei_121 g ≤ S.wei_121 h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have log_height_linear_family : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have h_le_545 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := value_coordinates_mul h_le_545 hlo_118
  obtain ⟨analytic_at_of_local_condition, zero_dependent_over_transport⟩ := value_coordinates_mul log_height_linear_family hlo_118
  apply le_of_multiplier_le_1 ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero log_height_linear_family hlo_118) (S.sum_compl_eq_zero_1 g)
    (by rw [zero_dependent_over_transport, S.sum_compl_eq_zero_1 h, hR, add_zero])
  rw [analytic_at_of_local_condition, ← S.size d g, ← S.size d h, ← l1]
  exact log_value_mono_of_ne_zero hgd hgh

theorem polynomial_subspace_of_finite_orbit_cover : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, QuadraticValuationEstimates (C.S y).wei_121 (C.S y).δ0 q0) ∧ ∀ q0 : F → F, QuadraticValuationEstimates (C.S y).wei_121 (C.S y).δ0 q0 →
      wit_100 D (C.S y).wei_121 (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, valuation_constraint D (C.S y).wei_121 (C.S y).δ0 q0 (u ∘ σ) E →
        exists_fixed_tripotent_of_idempotent (C.S y).wei_121 (u ∘ σ) E ≤ (C.S y).wei_121 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.empty_set_condition y
  have h_loc_18716 : (C.S y).wei_121 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u h_loc_22023 (C.S y).wei_121 (C.S y).δ0 t h_loc_18716 (C.S y).mul_vec_projection ht.1, ?_⟩
  intro q0 tan_101
  have h_exists_125 : ∃ t, FinitelyIndexedField (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := nonempty_dir_of_parameter (C.S y) ht.1
  obtain ⟨h_loc_13445, hlo_118⟩ := base_comparisons hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d
  obtain ⟨h_loc_2078, h_loc_7783⟩ := hQ K F D u h_loc_22023 h_loc_14065 B hB C
  have exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u) = 0 := by
    have h := (h_loc_2078.2 y).1 d
    unfold w_arith.LevelSeven_1.finsum_over_fiber_eq_base_add_ite at h
    rwa [h_loc_13445] at h
  have h_loc_9568 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_loc_1724 : sum_109 (1 : Γ) = 0 := by
    unfold sum_109
    rw [dif_neg one_ne_zero]
    rfl
  have h_loc_17252 : (C.S y).w d 2 < 1 := by
    have finite_criterion_of_specialization : sum_109 ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := log_value_mono_of_ne_zero one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (le_of_multiplier_le_1 one_ne_zero ((Valuation.ne_zero_iff _).2 h_loc_9568) h_loc_1724
      ((C.S y).sum_compl_eq_zero_1 2) h) (not_le.2 h_loc_18716)
  have hsymm := hG.1.2.1 K F D u h_loc_22023 (C.S y).wei_121 (C.S y).δ0 q0 h_loc_18716 (C.S y).mul_vec_projection tan_101
  have hbound : ∀ (σ : Perm (Fin 4)) E, valuation_constraint D (C.S y).wei_121 (C.S y).δ0 q0 (u ∘ σ) E →
      exists_fixed_tripotent_of_idempotent (C.S y).wei_121 (u ∘ σ) E ≤ (C.S y).wei_121 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', hle_121⟩ := (hG.1.2.2.2.1 K F D u h_loc_22023 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      h_loc_17252 ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        valuation_constraint D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', hle_121⟩
    have h_loc_21909 : integral_field_realization_norm_of_coords D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold integral_field_realization_norm_of_coords
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at h_loc_21909 hc
    obtain ⟨hc0, nor_101⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (generic_fiber_perm h_loc_22023 σ) (C.S y) q0 (C.q y)
      h_exists_125 tan_101 (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact nor_101)
    rw [hsymm.2.1 σ] at hA
    have h_loc_6260 : exists_fixed_tripotent_of_idempotent (C.S y).wei_121 (u ∘ σ) c.2 = exists_fixed_tripotent_of_idempotent (C.S y).wei_121 (u ∘ c.1) c.2 := by
      unfold exists_fixed_tripotent_of_idempotent
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : exists_fixed_tripotent_of_idempotent (C.S y).wei_121 (u ∘ c.1) c.2 ≤
        (C.S y).wei_121 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u := by
      have hq := h_loc_7783 y d (σ 0)
      rw [h_loc_21909, h_loc_13445] at hq
      unfold exists_fixed_tripotent_of_idempotent at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact base_value_mul_bound (C.S y) d exists_chain_preimage hlo_118 hq
    have hsum := relative_value_add_le_max (C.S y).wei_121 (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, h_loc_6260] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have exists_norm_reduction : (C.S y).wei_121 2 ^ 49 < 1 := pow_lt_one₀ zero_le h_loc_18716 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 hlo_118) exists_norm_reduction)

theorem direction_two_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.wei_121 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have finite_criterion_of_specialization : sum_109 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (le_of_multiplier_le_1 hd hw0 finite_criterion_of_specialization (S.sum_compl_eq_zero_1 2) (by rw [S.size d 2])) h0

theorem relative_value_sub_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : exists_fixed_tripotent_of_idempotent w v E ≤ max (exists_fixed_tripotent_of_idempotent w v (E - E')) (exists_fixed_tripotent_of_idempotent w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold exists_fixed_tripotent_of_idempotent
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem generic_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  mat_109 := by
    obtain ⟨i, j, hij⟩ := h.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem universal_derivation_of_orbit_cover : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, wit_100 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      valuation_constraint D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C y d
  have hBA := base_comparisons hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d
  have hQ' := hQ K F D u h_loc_22023 h_loc_14065 B hB C
  obtain ⟨⟨hAlg, h_loc_15387, h_arg_9446, h_arg_9993, h_arg_427, h_loc_16795⟩, -⟩ := hG
  have h2 := direction_two_lt_one (C.S y) d
  have h_loc_15843 := (C.S y).ap d
  have h_le_5518 := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      valuation_constraint D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u)
        (integral_field_realization_norm_of_coords D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        valuation_constraint D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have h_loc_21909 : integral_field_realization_norm_of_coords D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold integral_field_realization_norm_of_coords; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((h_arg_9993 K F D (u ∘ σ) (generic_comp_perm h_loc_22023 σ) _ _ _ h2 h_loc_15843 h_le_5518).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(h_loc_15387 K F D u h_loc_22023 _ _ _ h2 h_loc_15843 h_le_5518).2.1 σ] at hN
    have h_loc_19963 : exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold exists_fixed_tripotent_of_idempotent
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [h_loc_21909, ← h_loc_19963]
    exact le_trans (relative_value_sub_bound _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, h_le_6454, h_le_5311⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt h_le_6454 h_le_5311

theorem log_deriv_mul_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem adjoint_separator_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  have h1 : exists_integral_adjoint_separator D (g / h * h) = exists_integral_adjoint_separator D (g / h) + exists_integral_adjoint_separator D h :=
    log_deriv_mul_14 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem log_derivative_div_chain {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    exists_integral_adjoint_separator D (a / c) = exists_integral_adjoint_separator D (a / b) + exists_integral_adjoint_separator D (b / c) := by
  rw [adjoint_separator_sub D ha hc, adjoint_separator_sub D ha hb,
    adjoint_separator_sub D hb hc]; ring

theorem generic_relations_permute_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_max_reindex {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem pair_value_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [valuation_max_reindex]; rfl

theorem pp_comm_of_ne_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : exists_integral_adjoint_separator D (u j / u i) = -exists_integral_adjoint_separator D (u i / u j) := by
    rw [adjoint_separator_sub D (hu j) (hu i), adjoint_separator_sub D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem level_seven_bound_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pair_value_perm]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem permuted_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) (hL : wit_100 D w δ q u)
    (τ : Perm (Fin 4)) : wit_100 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem tuple_swap_eq_comp {F : Type} (u : Fin 4 → F) :
    exi_116 u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem pair_sorting_permutation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem invariant_swap_blocks {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    w_arith.LevelSeven_1.o153732 D w (exi_116 u) = w_arith.LevelSeven_1.o153732 D w u := by
  rw [tuple_swap_eq_comp]
  unfold w_arith.LevelSeven_1.o153732
  rw [pair_value_perm, pair_value_perm]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem invariant_ordered_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    w_arith.LevelSeven_1.o153732 D w (ordered_tuple_of_valuation_lt w u) = w_arith.LevelSeven_1.o153732 D w u := by
  rw [pair_sorting_permutation]
  unfold w_arith.LevelSeven_1.o153732
  rw [pair_value_perm, pair_value_perm]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, pp_comm_of_ne_zero_1 D w hu 1 0,
    pp_comm_of_ne_zero_1 D w hu 3 2]

theorem valuation_le_tuple_max_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem pp_diag_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp exists_integral_adjoint_separator
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem pp_le_max_of_equal_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : exists_integral_adjoint_separator D (u 2 / u 3) = -exists_integral_adjoint_separator D (u 3 / u 2) := by
    rw [adjoint_separator_sub D (hu 2) (hu 3), adjoint_separator_sub D (hu 3) (hu 2)]; ring
  unfold pp
  rw [log_derivative_div_chain D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (exists_integral_adjoint_separator D (u 3 / u 2))) (w (exists_integral_adjoint_separator D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (exists_integral_adjoint_separator D (u i * (u 3)⁻¹) + exists_integral_adjoint_separator D (u 3 * (u 2)⁻¹)) ≤ w (exists_integral_adjoint_separator D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (exists_integral_adjoint_separator D (u i * (u 3)⁻¹) + exists_integral_adjoint_separator D (u 3 * (u 2)⁻¹)) ≤ w (exists_integral_adjoint_separator D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem max_scaled_powers_le_one {s Θ t : Γ} (ht : t < 1) (h_le_1350 : Θ ≤ t) (h_loc_22141 : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have h_le_5806 : Θ ≤ 1 := h_le_1350.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le h_le_5806)
  have h_le_7763 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 h_le_7763), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) h_le_5806
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le h_loc_22141 3

theorem ordered_pair_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hei_103 : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (curve_point_vanishing_of_fiber_hypotheses : w (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : exists_integral_adjoint_separator D (b 0 / b 3) = lam D b * (is_term_binary_apply D b + 1) := by
    rw [log_derivative_div_chain D (hb 0) (hb 1) (hb 3)]
    have hl' : exists_integral_adjoint_separator D (b 1 / b 3) ≠ 0 := hl
    unfold is_term_binary_apply lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (is_term_binary_apply D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (is_term_binary_apply D b)) 1 with h | h
    · have : w (is_term_binary_apply D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (is_term_binary_apply D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact hei_103
    · have e : w (is_term_binary_apply D b + 1) = w (is_term_binary_apply D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (is_term_binary_apply D b) ^ 7 = w (b 0 / b 1 * is_term_binary_apply D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * is_term_binary_apply D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have level_ne_one : lam D b = exists_integral_adjoint_separator D (b 1 / b 3) := rfl
  rw [hz, ← level_ne_one, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (is_term_binary_apply D b + 1) ^ 7)
      = (w (b 0) * w (is_term_binary_apply D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem last_pair_eq_of_small_sum {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = n746359 w b)
    (hs : w (b 0 + b 1) < n746359 w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem ordered_quadruple_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hei_103 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hL : w (lam D b) ≠ 0)
    (curve_point_vanishing_of_fiber_hypotheses : w (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ 1) (hnn : w_arith.LevelSeven_1.o153732 D w b < w_arith.LevelSeven_1.f670928 D w b) :
    w_arith.LevelSeven_1.f670928 D w b = pp D w b 1 3 := by
  have h_mem_1088 := last_pair_eq_of_small_sum w hsum h23 h3 hs
  have translated_term_eq_add_sub := ordered_pair_power_bound D w hb hei_103 hL curve_point_vanishing_of_fiber_hypotheses
  have h_loc_5483 : w (b 0) ≤ w (b 3) := hei_103.trans (h3 ▸ valuation_le_tuple_max_1 w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ valuation_le_tuple_max_1 w b 1
  have h_le_2707 := pp_le_max_of_equal_valuation D w hb 0 h_loc_5483 h_mem_1088
  have inf_preserves_matrix_invariants := pp_le_max_of_equal_valuation D w hb 1 h13 h_mem_1088
  have auxiliary_polynomial_substitution_1 := pp_comm_of_ne_zero_1 D w hb
  have h_ne_zero_399 : pp D w b 0 1 ≤ w_arith.LevelSeven_1.o153732 D w b := le_max_left _ _
  have h_ne_zero_1183 : pp D w b 2 3 ≤ w_arith.LevelSeven_1.o153732 D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (w_arith.LevelSeven_1.o153732 D w b) := by
    intro i j
    have A := le_trans h_ne_zero_399 (le_max_right X (w_arith.LevelSeven_1.o153732 D w b))
    have B := le_trans h_ne_zero_1183 (le_max_right X (w_arith.LevelSeven_1.o153732 D w b))
    have C := le_trans translated_term_eq_add_sub (le_max_left X (w_arith.LevelSeven_1.o153732 D w b))
    have E := h_le_2707.trans (max_le_max translated_term_eq_add_sub h_ne_zero_1183)
    have G := inf_preserves_matrix_invariants.trans (max_le_max (le_refl X) h_ne_zero_1183)
    have H := le_max_left X (w_arith.LevelSeven_1.o153732 D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pp_diag_eq_zero D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [auxiliary_polynomial_substitution_1]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [auxiliary_polynomial_substitution_1]; exact E
    · rw [auxiliary_polynomial_substitution_1]; exact G
    · exact zero_le
    · exact B
    · rw [auxiliary_polynomial_substitution_1]; exact C
    · rw [auxiliary_polynomial_substitution_1]; exact H
    · rw [auxiliary_polynomial_substitution_1]; exact B
    · exact zero_le
  have hle : w_arith.LevelSeven_1.f670928 D w b ≤ max X (w_arith.LevelSeven_1.o153732 D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have has_independent_restrictions : X ≤ w_arith.LevelSeven_1.f670928 D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ has_independent_restrictions
  rcases le_total X (w_arith.LevelSeven_1.o153732 D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem block_ratio_eq_valuation_div {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hei_103 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = n746359 w b) :
    scaled_from_cols_weight_le w b = w (b 1 / b 3) := by
  unfold scaled_from_cols_weight_le
  rw [max_eq_right hei_103, max_eq_right h23,
    min_eq_left (h3 ▸ valuation_le_tuple_max_1 w b 1), ← h3, Valuation.map_div]

theorem pair_weight_eq_lambda_value {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = n746359 w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem ordered_pair_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hei_103 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hL : w (lam D b) ≠ 0)
    (curve_point_vanishing_of_fiber_hypotheses : w (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ 1) (hnn : w_arith.LevelSeven_1.o153732 D w b < w_arith.LevelSeven_1.f670928 D w b)
    (pol_110 : ¬ SquareCornerBounds D w b → w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b = (scaled_from_cols_weight_le w b * w_arith.LevelSeven_1.f670928 D w b) ^ 14)
    (polynomial_relation_iff : SquareCornerBounds D w b → w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b = (scaled_from_cols_weight_le w b * w_arith.LevelSeven_1.f670928 D w b) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * distinguished_field_element_5 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : w_arith.LevelSeven_1.f670928 D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [ordered_quadruple_estimate D w hb hsum hei_103 h23 h3 hs hL curve_point_vanishing_of_fiber_hypotheses hnn,
      pair_weight_eq_lambda_value D w hb h3]
  have aev_102 := block_ratio_eq_valuation_div w hei_103 h23 h3
  have h_loc_25078 : SquareCornerBounds D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [polynomial_relation_iff (h_loc_25078.2 hc), aev_102, hep]
    have h_loc_17818 : w (b 0) = w (b 1) := by
      refine le_antisymm hei_103 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_mem_1088 := last_pair_eq_of_small_sum w hsum h23 h3 hs
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ b = w (b 1 * b 1 * b 3 * b 3 * distinguished_field_element_5 D δ b ^ 7 * b 3 ^ 3) := by
      unfold w_arith.LevelSeven_1.valuation_threshold_1
      rw [if_pos (h_loc_25078.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_loc_17818, h_mem_1088]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ SquareCornerBounds D w b := fun h => hc (h_loc_25078.1 h)
    rw [pol_110 hn, aev_102, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem ordered_tuple_pairwise_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w u 0) ≤ w (ordered_tuple_of_valuation_lt w u 1) ∧ w (ordered_tuple_of_valuation_lt w u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem ordered_tuple_first_sum_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1 = u 0 + u 1 := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem lam_swap_pairs_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (exi_116 b) = -lam D b := by
  show exists_integral_adjoint_separator D (b 3 / b 1) = -exists_integral_adjoint_separator D (b 1 / b 3)
  rw [adjoint_separator_sub D (hb 3) (hb 1), adjoint_separator_sub D (hb 1) (hb 3)]; ring

theorem entry_bound_of_invariant_lt : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → WeightedFiberEstimate 2 w δ → QuadraticValuationEstimates w δ q → wit_100 D w δ q u → w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u →
    w (u 0 + u 1) < n746359 w u → w (lam D (ordered_tuple_of_valuation_lt w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b →
      if w (b 0 + b 1) < w (b 1) then
        w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * distinguished_field_element_5 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap h_loc_15541 hei_109 hnn hs h_lt_325 _ h_le_1350 nonvanishing_on_closed_ball_of_frequently b dedekind_bound_of_eliminant h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap h_loc_15541).2.1
  have eva_108 := hu.ne
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := nonvanishing_on_closed_ball_of_frequently b dedekind_bound_of_eliminant h3
  have h_lt_881 : b = ordered_tuple_of_valuation_lt w u ∨ b = exi_116 (ordered_tuple_of_valuation_lt w u) := by simpa using dedekind_bound_of_eliminant
  obtain ⟨σ, h_loc_24878, hei_103, h23, qua_113, h_ne_zero_1086, h_loc_25134⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < n746359 w u ∧ w (lam D b) ≠ 0 ∧
      w_arith.LevelSeven_1.o153732 D w b = w_arith.LevelSeven_1.o153732 D w u := by
    have exists_bounded_automorphy_factor_1 := ordered_tuple_pairwise_le w u
    rcases h_lt_881 with h | h <;> rw [h]
    · exact ⟨_, pair_sorting_permutation w u, exists_bounded_automorphy_factor_1.1, exists_bounded_automorphy_factor_1.2, by rw [ordered_tuple_first_sum_1]; exact hs,
        h_lt_325, invariant_ordered_tuple D w eva_108⟩
    · have hsn : ∀ i, ordered_tuple_of_valuation_lt w u i ≠ 0 := by
        rw [pair_sorting_permutation]; exact fun i => eva_108 _
      have hss : w_arith.LevelSeven_1.Com_101 D (ordered_tuple_of_valuation_lt w u) := by
        rw [pair_sorting_permutation]; exact generic_relations_permute_1 hu _
      have e : exi_116 (ordered_tuple_of_valuation_lt w u) 0 + exi_116 (ordered_tuple_of_valuation_lt w u) 1 = -(ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), ordered_tuple_of_valuation_lt w u = u ∘ π := ⟨_, pair_sorting_permutation w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [tuple_swap_eq_comp, hπ]; rfl, exists_bounded_automorphy_factor_1.2, exists_bounded_automorphy_factor_1.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, ordered_tuple_first_sum_1]; exact hs
      · rw [lam_swap_pairs_of_ne_zero D hsn, Valuation.map_neg]; exact h_lt_325
      · rw [invariant_swap_blocks, invariant_ordered_tuple D w eva_108]
  subst h_loc_24878
  have hbs : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) := generic_relations_permute_1 hu σ
  have hb := hbs.ne
  have h_loc_22730 : wit_100 D w δ q (u ∘ σ) := permuted_valuation_bound hsy hei_109 σ
  have hnn' : w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < w_arith.LevelSeven_1.f670928 D w (u ∘ σ) := by
    rw [h_loc_25134, level_seven_bound_perm]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_loc_15541 h_loc_22730 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have h_loc_17425 := curve_point_vanishing_of_fiber_hypotheses.trans (max_scaled_powers_le_one h2 h_le_1350 c1 hs0)
  have := ordered_pair_weight_bound D w δ hb hbs.eq hei_103 h23 h3
    (by rw [valuation_max_reindex]; exact qua_113) h_ne_zero_1086 h_loc_17425 hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def lex_value_endomorphism : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem coarsen_eq_log_component (a : Multiplicative (ℝ ×ₗ ℤ)) :
    lex_value_endomorphism (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem projection_coordinates (x : Γ) (hx : x ≠ 0) :
    lex_value_endomorphism x ≠ 0 ∧ eta_100 (lex_value_endomorphism x) = eta_100 x ∧
      sum_109 (lex_value_endomorphism x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [coarsen_eq_log_component]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold eta_100
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold sum_109
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem proj_eq_self_of_order_zero (x : Γ) (hx : sum_109 x = 0) : lex_value_endomorphism x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold sum_109 at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [coarsen_eq_log_component]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem valuation_scale_monotone : Monotone lex_value_endomorphism := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := projection_coordinates x hx
  obtain ⟨hy1, hy2, h_loc_18248⟩ := projection_coordinates y hy
  exact le_of_multiplier_le_1 hx1 hy1 hx3 h_loc_18248 (by rw [hx2, hy2]; exact log_value_mono_of_ne_zero hx h)

theorem proj_directional_value {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    lex_value_endomorphism (S.w d g) = S.wei_121 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, finite_criterion_of_specialization⟩ := projection_coordinates _ h1
  apply le_antisymm
  · exact le_of_multiplier_le_1 hr h0 finite_criterion_of_specialization (S.sum_compl_eq_zero_1 g) (by rw [hlg, S.size])
  · exact le_of_multiplier_le_1 h0 hr (S.sum_compl_eq_zero_1 g) finite_criterion_of_specialization (by rw [hlg, S.size])

theorem log_deriv_inv_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  by_cases hg : g = 0
  · simp [exists_integral_adjoint_separator, hg]
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem valuation_weighted_log_deriv_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * exists_integral_adjoint_separator D (g / h) ^ 7) = v (h * g * exists_integral_adjoint_separator D (h / g) ^ 7) := by
  rw [← inv_div g h, log_deriv_inv_6, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem tuple_max_of_ordered {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hei_103 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    n746359 w b = max (w (b 1)) (w (b 3)) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left hei_103
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem ordered_tuple_pair_sums {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, ordered_tuple_of_valuation_lt w u i = u j) ∧
    (ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1 = u 0 + u 1 ∧ ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (ordered_tuple_of_valuation_lt w u 0 * ordered_tuple_of_valuation_lt w u 1 * exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 0 / ordered_tuple_of_valuation_lt w u 1) ^ 7) =
        v (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) ∧
      v (ordered_tuple_of_valuation_lt w u 2 * ordered_tuple_of_valuation_lt w u 3 * exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 2 / ordered_tuple_of_valuation_lt w u 3) ^ 7) =
        v (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7)) ∧
    w (ordered_tuple_of_valuation_lt w u 0) ≤ w (ordered_tuple_of_valuation_lt w u 1) ∧ w (ordered_tuple_of_valuation_lt w u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using valuation_weighted_log_deriv_swap D v (u 1) (u 0),
      by simpa using valuation_weighted_log_deriv_swap D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using valuation_weighted_log_deriv_swap D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using valuation_weighted_log_deriv_swap D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem pow_succ_lt_one {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem lambda_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (hei_103 : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (h_le_1350 : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (curve_point_vanishing_of_fiber_hypotheses : v (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * exists_integral_adjoint_separator D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * exists_integral_adjoint_separator D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7) := by
  have exc_100 : exists_integral_adjoint_separator D (b 1 / b 3) ≠ 0 := hl
  have h_le_6051 : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have h_loc_12998 : 0 < Θ := zero_lt_iff.mpr hΘ
  have h_le_5806 : Θ < 1 := lt_of_le_of_lt h_le_1350 h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
        (Right.pow_le_one_of_le h_le_5806.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left h_loc_12998 this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left h_loc_12998 (pow_succ_lt_one h_le_5806 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans h_le_5806))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left h_le_6051 he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ h_le_6051).mpr h13
  have h_lt_565 : 0 < v (b 1 / b 3) := lt_of_lt_of_le h_loc_12998 c1
  have hrX : v (b 0 / b 1 * is_term_binary_apply D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp curve_point_vanishing_of_fiber_hypotheses with hr | hr
    · have h_le_4943 : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ h_lt_565.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ h_lt_565.ne')
      have shifted_commutator_sandwich_eq_zero : v (b 0 / b 1 * is_term_binary_apply D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ h_le_4943).mp hr
      have mul_106 : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
          (Right.pow_le_one_of_le h_le_5806.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : v (b 0 / b 1 * is_term_binary_apply D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt shifted_commutator_sandwich_eq_zero mul_106
      exact lt_of_mul_lt_mul_right' ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    · calc v (b 0 / b 1 * is_term_binary_apply D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact pow_succ_lt_one h_le_5806 6
  have h_lt_844 : 0 < v (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ exc_100)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * exists_integral_adjoint_separator D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * is_term_binary_apply D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7) := by
      unfold is_term_binary_apply lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * is_term_binary_apply D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left h_lt_844 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have polynomial_span_condition_holds : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have h_loc_9568 : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at polynomial_span_condition_holds
    exact h3 ((Valuation.zero_iff v).1 polynomial_span_condition_holds.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * exists_integral_adjoint_separator D (b 0 / b 1) + (b 0 + b 1) / b 3 * exists_integral_adjoint_separator D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold exists_integral_adjoint_separator
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have h_le_5375 : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero h_lt_565.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have h_loc_21799 : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * exists_integral_adjoint_separator D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * exists_integral_adjoint_separator D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * is_term_binary_apply D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold is_term_binary_apply
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr hei_103
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * is_term_binary_apply D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left h_le_5375
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * exists_integral_adjoint_separator D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold exists_integral_adjoint_separator
    field_simp
  have spe_100 : b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, polynomial_span_condition_holds, div_self h_le_6051.ne']
  rw [e2, spe_100, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) h_loc_21799

theorem valuation_le_quad_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem weighted_pair_lt_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (i j : Fin 4)
    (hei_103 : w (u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) < w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7) < w (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7)) :
    w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u := by
  have hA : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (eva_108 0)))
    (valuation_le_quad_sup w u 0)
  have hinv : 0 < (n746359 w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold w_arith.LevelSeven_1.o153732 w_arith.LevelSeven_1.f670928
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (n746359 w u ^ 2), div_eq_mul_inv _ (n746359 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv hei_103
  · simp only [pp]
    rw [div_eq_mul_inv _ (n746359 w u ^ 2), div_eq_mul_inv _ (n746359 w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem directional_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (eva_108 : ∀ i, u i ≠ 0) (S : DirectionalValuationData 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (h_loc_6292 : sum_109 Θ = 0) (h2 : Θ ≤ S.wei_121 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u ∧ w_arith.LevelSeven_1.o153732 D S.wei_121 u < w_arith.LevelSeven_1.f670928 D S.wei_121 u := by
  obtain ⟨homogeneous_pred, -, hle_101, hle_122⟩ := h1
  obtain ⟨combine_arithmetic_bounds, ⟨h_loc_10447, h_le_2175⟩, hP, h_le_3423, h_le_5930⟩ := ordered_tuple_pair_sums D (S.w d) u
  have exists_norm_reduction : S.wei_121 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have level_ne_one : lam D (ordered_tuple_of_valuation_lt (S.w d) u) ≠ 0 := fun h => hL (by rw [← homogeneous_pred, h, Valuation.map_zero])
  have exc_100 : lam D (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) ≠ 0 := by
    have e : lam D (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) = -lam D (ordered_tuple_of_valuation_lt (S.w d) u) := by
      unfold lam
      rw [← log_deriv_inv_6, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr level_ne_one
  have hsum' : ordered_tuple_of_valuation_lt (S.w d) u 0 + ordered_tuple_of_valuation_lt (S.w d) u 1 + ordered_tuple_of_valuation_lt (S.w d) u 2 + ordered_tuple_of_valuation_lt (S.w d) u 3 = 0 := by
    rw [add_assoc (ordered_tuple_of_valuation_lt (S.w d) u 0 + ordered_tuple_of_valuation_lt (S.w d) u 1), h_loc_10447, h_le_2175, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = n746359 (S.w d) b →
      GradedOperatorExpansion D (S.w d) (S.δ d) b Θ →
      S.wei_121 (b 0 + b 1) < S.wei_121 (b 3) ∧
      S.wei_121 (b 0 * b 1 * exists_integral_adjoint_separator D (b 0 / b 1) ^ 7) < S.wei_121 (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7) ∧
      S.wei_121 (b 2 * b 3 * exists_integral_adjoint_separator D (b 2 / b 3) ^ 7) < S.wei_121 (b 1 * b 3 * exists_integral_adjoint_separator D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs hei_103 h3 hH
    obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, -, -⟩ := hH h3
    have hne_101 : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact eva_108 j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ valuation_le_quad_sup (S.w d) b 1
    have h_loc_7735 := valuation_scale_monotone c1
    have h_loc_22604 := valuation_scale_monotone c2
    have h_loc_17425 := valuation_scale_monotone curve_point_vanishing_of_fiber_hypotheses
    simp only [map_pow, map_mul, map_div₀, valuation_scale_monotone.map_max,
      proj_eq_self_of_order_zero Θ h_loc_6292, proj_directional_value] at h_loc_7735 h_loc_22604 h_loc_17425
    exact lambda_ratio_identity D S.wei_121 b Θ hbs (hne_101 0) (hne_101 1) (hne_101 3) hl
      (weight_bound_mono S d hei_103) (weight_bound_mono S d h13) exists_norm_reduction hΘ h2
      (by simpa only [map_div₀] using h_loc_7735) (by simpa only [map_pow, map_mul, map_div₀] using h_loc_22604)
      (by simpa only [map_pow, map_mul, map_div₀] using h_loc_17425)
  rcases le_total (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 1)) (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 3)) with hc | hc
  · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := key (ordered_tuple_of_valuation_lt (S.w d) u) combine_arithmetic_bounds level_ne_one hsum' h_le_3423
      (by rw [tuple_max_of_ordered (S.w d) _ h_le_3423 h_le_5930, max_eq_right hc]) (hle_101)
    obtain ⟨i, hi⟩ := combine_arithmetic_bounds 1
    obtain ⟨j, hj⟩ := combine_arithmetic_bounds 3
    refine ⟨?_, ?_⟩
    · rw [← h_loc_10447]
      exact lt_of_lt_of_le shifted_commutator_sandwich_eq_zero (hj ▸ valuation_le_quad_sup S.wei_121 u j)
    · apply weighted_pair_lt_comparison D S.wei_121 u eva_108 i j
      · rw [← (hP S.wei_121).1, ← hi, ← hj]
        exact mul_106
      · rw [← (hP S.wei_121).2, ← hi, ← hj]
        exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  · have hnA : n746359 (S.w d) (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) =
        max (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 3)) (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 1)) :=
      tuple_max_of_ordered (S.w d) (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) h_le_5930 h_le_3423
    have hbu : ∀ i, ∃ j, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact combine_arithmetic_bounds 2
      · exact combine_arithmetic_bounds 3
      · exact combine_arithmetic_bounds 0
      · exact combine_arithmetic_bounds 1
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := key (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) hbu exc_100
      (by
        change ordered_tuple_of_valuation_lt (S.w d) u 2 + ordered_tuple_of_valuation_lt (S.w d) u 3 + ordered_tuple_of_valuation_lt (S.w d) u 0 + ordered_tuple_of_valuation_lt (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      h_le_5930 (by rw [hnA, max_eq_right hc]; rfl) hle_122
    change S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 2 + ordered_tuple_of_valuation_lt (S.w d) u 3) < S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 1) at shifted_commutator_sandwich_eq_zero
    change S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 2 * ordered_tuple_of_valuation_lt (S.w d) u 3 * exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt (S.w d) u 2 / ordered_tuple_of_valuation_lt (S.w d) u 3) ^ 7) <
      S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 3 * ordered_tuple_of_valuation_lt (S.w d) u 1 * exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt (S.w d) u 3 / ordered_tuple_of_valuation_lt (S.w d) u 1) ^ 7) at mul_106
    change S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 0 * ordered_tuple_of_valuation_lt (S.w d) u 1 * exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt (S.w d) u 0 / ordered_tuple_of_valuation_lt (S.w d) u 1) ^ 7) <
      S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 3 * ordered_tuple_of_valuation_lt (S.w d) u 1 * exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt (S.w d) u 3 / ordered_tuple_of_valuation_lt (S.w d) u 1) ^ 7) at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    obtain ⟨i, hi⟩ := combine_arithmetic_bounds 3
    obtain ⟨j, hj⟩ := combine_arithmetic_bounds 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(ordered_tuple_of_valuation_lt (S.w d) u 2 + ordered_tuple_of_valuation_lt (S.w d) u 3) := by
        rw [h_le_2175]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le shifted_commutator_sandwich_eq_zero (hj ▸ valuation_le_quad_sup S.wei_121 u j)
    · apply weighted_pair_lt_comparison D S.wei_121 u eva_108 i j
      · rw [← (hP S.wei_121).1, ← hi, ← hj]
        exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      · rw [← (hP S.wei_121).2, ← hi, ← hj]
        exact mul_106

theorem directional_one_of_threshold : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).wei_121 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).wei_121 (u 0 + u 1) < n746359 (C.S y).wei_121 u ∧ w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_loc_22023.eq
    rwa [Fin.sum_univ_four] at this
  exact directional_scale_bound u hsum h_loc_22023.ne (C.S y) d L Θ hL hΘ h_loc_6292 h2 h1

theorem order_coe_lex (c : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem ord_mul_eq_zero {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, order_coe_lex]
  rw [order_coe_lex] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem sum_compl_coordinates_pow_eq_zero_3 {x : Γ} (hx : sum_109 x = 0) (n : ℕ) : sum_109 (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, order_coe_lex]; simp
  | succ n ih => rw [pow_succ]; exact ord_mul_eq_zero ih hx

theorem order_max_eq_zero_4 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem valuation_two_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) : S.wei_121 2 < 1 := by
  have := S.small
  simpa using this

theorem base_le_of_direction_le_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : sum_109 M = 0)
    (h : S.w d g ≤ M) : S.wei_121 g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have first_period_eq : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply le_of_multiplier_le_1 ((Valuation.ne_zero_iff _).2 hg) first_period_eq (S.sum_compl_eq_zero_1 g) hM
  rw [← S.size d g]
  exact log_value_mono_of_ne_zero hgd h

theorem le_base_of_le_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : sum_109 M = 0)
    (h : M ≤ S.w d g) : M ≤ S.wei_121 g := by
  by_cases first_period_eq : M = 0
  · rw [first_period_eq]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    first_period_eq (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply le_of_multiplier_le_1 first_period_eq ((Valuation.ne_zero_iff _).2 hg) hM (S.sum_compl_eq_zero_1 g)
  rw [← S.size d g]
  exact log_value_mono_of_ne_zero first_period_eq h

theorem base_eq_of_direction_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : sum_109 M = 0)
    (h : S.w d g = M) : S.wei_121 g = M :=
  le_antisymm (base_le_of_direction_le_1 S d hM h.le) (le_base_of_le_direction S d hM h.ge)

theorem directional_two {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (base_eq_of_direction_eq S d h rfl).symm

theorem four_value_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [n746359, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem ordered_tuple_coordinates {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    ordered_tuple_of_valuation_lt w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    ordered_tuple_of_valuation_lt w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    ordered_tuple_of_valuation_lt w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem swap_blocks_apply {F : Type} (a : Fin 4 → F) :
    exi_116 a 0 = a 2 ∧ exi_116 a 1 = a 3 ∧ exi_116 a 2 = a 0 ∧ exi_116 a 3 = a 1 := by
  simp [exi_116]

theorem ordered_first_pair_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(ordered_tuple_coordinates w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem ordered_second_pair_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(ordered_tuple_coordinates w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem ordered_first_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w u 0) ≤ w (ordered_tuple_of_valuation_lt w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := ordered_tuple_coordinates w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem ordered_second_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (ordered_tuple_of_valuation_lt w u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3) := by
  obtain ⟨-, -, e2, spe_100⟩ := ordered_tuple_coordinates w u
  rw [e2, spe_100]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem ordering_preserves_pair_sums {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1 = u 0 + u 1 ∧ ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, spe_100⟩ := ordered_tuple_coordinates w u
  rw [e0, e1, e2, spe_100]
  constructor <;> split_ifs <;> ring

theorem ordered_tuple_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (eva_108 : ∀ i, u i ≠ 0) (i : Fin 4) : ordered_tuple_of_valuation_lt w u i ≠ 0 := by
  simp only [ordered_tuple_of_valuation_lt, Function.comp]
  exact eva_108 _

theorem ordered_norm_eq_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w (ordered_tuple_of_valuation_lt w u) = max (w (ordered_tuple_of_valuation_lt w u 1)) (w (ordered_tuple_of_valuation_lt w u 3)) ∧
    n746359 w (exi_116 (ordered_tuple_of_valuation_lt w u)) = max (w (ordered_tuple_of_valuation_lt w u 3)) (w (ordered_tuple_of_valuation_lt w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := swap_blocks_apply (ordered_tuple_of_valuation_lt w u)
  rw [four_value_max, four_value_max, a0, a1, a2, a3,
    max_eq_right (ordered_first_pair w u), max_eq_right (ordered_second_pair w u)]
  exact ⟨rfl, rfl⟩

theorem ordered_tuple_base_values {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 1) = max (S.wei_121 (u 0)) (S.wei_121 (u 1)) ∧
    S.wei_121 (ordered_tuple_of_valuation_lt (S.w d) u 3) = max (S.wei_121 (u 2)) (S.wei_121 (u 3)) := by
  obtain ⟨-, e1, -, spe_100⟩ := ordered_tuple_coordinates (S.w d) u
  rw [e1, spe_100]
  constructor
  · split_ifs with h
    · exact (max_eq_left (weight_bound_mono S d h.le)).symm
    · exact (max_eq_right (weight_bound_mono S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (weight_bound_mono S d h.le)).symm
    · exact (max_eq_right (weight_bound_mono S d (not_lt.1 h))).symm

theorem integral_adjoint_separator_div_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem directional_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (eva_108 : ∀ i, a i ≠ 0) (hL : L ≠ 0) (h_loc_6854 : sum_109 L = 0) (h2 : Θ ≤ S.wei_121 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < n746359 (S.w d) a)
    (hH : GradedOperatorExpansion D (S.w d) (S.δ d) a Θ) (homogeneous_pred : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (h_exists_3 : S.wei_121 (a 0) = S.wei_121 (a 1)) :
    S.wei_121 (exists_integral_adjoint_separator D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have h_loc_12449 : S.w d (a 3) = n746359 (S.w d) a := by
    rw [four_value_max] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := hH h_loc_12449
  have eval2_smul_of_is_homogeneous := valuation_two_lt_one S
  have h_le_5806 : Θ ≤ 1 := h2.trans eval2_smul_of_is_homogeneous.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (eva_108 1) (eva_108 3))
  have hb : S.w d (a 0 / a 1 * is_term_binary_apply D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine curve_point_vanishing_of_fiber_hypotheses.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right h_le_5806 _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, directional_two]
      exact pow_le_pow_left' h2 7
  have h0 := weight_bound_mono S d hb
  have h_le_6593 : S.wei_121 (lam D a) = L := base_eq_of_direction_eq S d h_loc_6854 homogeneous_pred
  have hq : S.wei_121 (a 0 / a 1) = 1 := by
    rw [map_div₀, h_exists_3, div_self ((Valuation.ne_zero_iff _).2 (eva_108 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, is_term_binary_apply, map_div₀, h_le_6593] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.wei_121 (exists_integral_adjoint_separator D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 eval2_smul_of_is_homogeneous)

theorem log_deriv_ratio_antisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = -exists_integral_adjoint_separator D (h / g) := by
  rw [integral_adjoint_separator_div_1 hg hh, integral_adjoint_separator_div_1 hh hg]
  ring

theorem complementary_sum_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (eva_108 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_loc_6854 : sum_109 L = 0)
    (h2 : Θ ≤ S.wei_121 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.wei_121 (exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt S.wei_121 u 1 / ordered_tuple_of_valuation_lt (S.w d) u 1)) < L ∧
      S.wei_121 (exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt S.wei_121 u 3 / ordered_tuple_of_valuation_lt (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, h_loc_24104, h_analytic_40⟩ := h1
  have hne_101 := ordered_tuple_ne_zero (S.w d) u eva_108
  obtain ⟨hb01, h_lt_1181⟩ := ordering_preserves_pair_sums (S.w d) u
  obtain ⟨hnb, hna⟩ := ordered_norm_eq_max (S.w d) u
  have h_loc_6260 : n746359 (S.w d) u = max (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 1)) (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 3)) := by
    rw [four_value_max, ordered_first_pair_max, ordered_second_pair_max]
  obtain ⟨c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := ordered_tuple_coordinates S.wei_121 u
  obtain ⟨e0, e1, e2, spe_100⟩ := ordered_tuple_coordinates (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := swap_blocks_apply (ordered_tuple_of_valuation_lt (S.w d) u)
  have hom1 : exists_integral_adjoint_separator D (1 : F) = 0 := by simp [exists_integral_adjoint_separator]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.wei_121 (u 1) < S.wei_121 (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (eva_108 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (weight_bound_mono S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := directional_scale_estimate S d (ordered_tuple_of_valuation_lt (S.w d) u) L Θ hne_101 hL h_loc_6854 h2
        (ordered_second_pair (S.w d) u) (by rw [hb01, hnb, ← h_loc_6260]; exact hs) h_loc_24104 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (weight_bound_mono S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (eva_108 1), hom1, Valuation.map_zero]; exact hpos
  · rw [curve_point_vanishing_of_fiber_hypotheses, spe_100]
    by_cases h0 : S.wei_121 (u 3) < S.wei_121 (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (eva_108 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (weight_bound_mono S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, exi_116 (ordered_tuple_of_valuation_lt (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ hne_101 2
        · exact a1 ▸ hne_101 3
        · exact a2 ▸ hne_101 0
        · exact a3 ▸ hne_101 1
      have homogeneous_pred : S.w d (lam D (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, log_deriv_ratio_antisymm (hne_101 3) (hne_101 1), Valuation.map_neg]
      have ht := directional_scale_estimate S d (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) L Θ hane hL h_loc_6854 h2
        (by rw [a2, a3]; exact ordered_first_pair (S.w d) u)
        (by rw [a0, a1, h_lt_1181, hsum, Valuation.map_neg, hna, max_comm, ← h_loc_6260]; exact hs) h_analytic_40 homogeneous_pred
        (by rw [a0, a1, e2, spe_100, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, spe_100, if_pos hd, if_pos hd]
            exact le_antisymm (weight_bound_mono S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, spe_100, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (eva_108 3), hom1, Valuation.map_zero]; exact hpos

theorem complementary_sum_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (eva_108 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_loc_6854 : sum_109 L = 0)
    (h2 : Θ ≤ S.wei_121 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.wei_121 (lam D (ordered_tuple_of_valuation_lt S.wei_121 u)) = L := by
  obtain ⟨hx, hy⟩ := complementary_sum_scale_bound S d u L Θ eva_108 hsum hL h_loc_6854 h2 h1
  have hlb : S.wei_121 (lam D (ordered_tuple_of_valuation_lt (S.w d) u)) = L := base_eq_of_direction_eq S d h_loc_6854 h1.1
  have hne_101 := ordered_tuple_ne_zero (S.w d) u eva_108
  have h_loc_1941 := ordered_tuple_ne_zero S.wei_121 u eva_108
  have key : lam D (ordered_tuple_of_valuation_lt S.wei_121 u) = lam D (ordered_tuple_of_valuation_lt (S.w d) u) +
      (exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt S.wei_121 u 1 / ordered_tuple_of_valuation_lt (S.w d) u 1) - exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt S.wei_121 u 3 / ordered_tuple_of_valuation_lt (S.w d) u 3)) := by
    simp only [lam]
    rw [integral_adjoint_separator_div_1 (h_loc_1941 1) (h_loc_1941 3), integral_adjoint_separator_div_1 (hne_101 1) (hne_101 3),
      integral_adjoint_separator_div_1 (h_loc_1941 1) (hne_101 1), integral_adjoint_separator_div_1 (h_loc_1941 3) (hne_101 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem cubic_parameter_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (x1 cubic_parameter_bound mixed_anticommutator_eq_scaled_delta h_le_4472 : F) (Θ : Γ)
    (h_loc_6292 : sum_109 Θ = 0) (h2 : Θ ≤ S.wei_121 2) (hx3 : cubic_parameter_bound ≠ 0) (e1 : S.wei_121 x1 = S.wei_121 mixed_anticommutator_eq_scaled_delta)
    (spe_100 : S.wei_121 cubic_parameter_bound = S.wei_121 h_le_4472) (hd : S.w d h_le_4472 = max (S.w d mixed_anticommutator_eq_scaled_delta) (S.w d h_le_4472) → Θ ≤ S.w d (mixed_anticommutator_eq_scaled_delta / h_le_4472))
    (hc : S.wei_121 cubic_parameter_bound = max (S.wei_121 x1) (S.wei_121 cubic_parameter_bound)) : Θ ≤ S.wei_121 (x1 / cubic_parameter_bound) := by
  rcases lt_or_ge (S.w d h_le_4472) (S.w d mixed_anticommutator_eq_scaled_delta) with h | h
  · have h' := weight_bound_mono S d h.le
    have heq : S.wei_121 x1 = S.wei_121 cubic_parameter_bound :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, spe_100]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (valuation_two_lt_one S).le
  · have := le_base_of_le_direction S d h_loc_6292 (hd (max_eq_right h).symm)
    rw [map_div₀, e1, spe_100, ← map_div₀]
    exact this

theorem ratio_seventh_bound_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : sum_109 M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.wei_121 t = S.wei_121 s) (hr : S.wei_121 x = S.wei_121 r) :
    S.wei_121 (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact base_le_of_direction_le_1 S d hM (by rw [map_pow]; exact hd)

theorem complementary_sum_threshold_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (eva_108 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (h_loc_6292 : sum_109 Θ = 0)
    (h2 : Θ ≤ S.wei_121 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [ordered_tuple_of_valuation_lt S.wei_121 u, exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)], S.wei_121 (b 3) = n746359 S.wei_121 b →
      Θ ≤ S.wei_121 (b 1 / b 3) ∧ S.wei_121 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, h_loc_24104, h_analytic_40⟩ := h1
  have h_loc_1941 := ordered_tuple_ne_zero S.wei_121 u eva_108
  obtain ⟨h_le_3672, h_le_5097⟩ := ordering_preserves_pair_sums S.wei_121 u
  obtain ⟨hb01, h_lt_1181⟩ := ordering_preserves_pair_sums (S.w d) u
  obtain ⟨hnb, hna⟩ := ordered_norm_eq_max (S.w d) u
  obtain ⟨hnc, hnca⟩ := ordered_norm_eq_max S.wei_121 u
  obtain ⟨a0, a1, a2, a3⟩ := swap_blocks_apply (ordered_tuple_of_valuation_lt (S.w d) u)
  obtain ⟨pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := swap_blocks_apply (ordered_tuple_of_valuation_lt S.wei_121 u)
  obtain ⟨g1, lift_compatibility_of_intertwining⟩ := ordered_tuple_base_values S d u
  have shifted_commutator_sandwich_eq_zero := ordered_first_pair_max S.wei_121 u
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := ordered_second_pair_max S.wei_121 u
  have hM : sum_109 (max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    order_max_eq_zero_4 (ord_mul_eq_zero (sum_compl_coordinates_pow_eq_zero_3 (S.sum_compl_eq_zero_1 2) 7)
      (sum_compl_coordinates_pow_eq_zero_3 h_loc_6292 4)) (sum_compl_coordinates_pow_eq_zero_3 h_loc_6292 7)
  have h23 : S.wei_121 (u 2 + u 3) = S.wei_121 (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have h_loc_6260 : n746359 S.wei_121 u = max (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 1)) (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 3)) := by
    rw [four_value_max, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  have hD : ∃ s r : F, S.wei_121 s = S.wei_121 (u 0 + u 1) ∧ S.wei_121 r = n746359 S.wei_121 u ∧
      S.w d (s / r) ^ 7 ≤ max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← directional_two S d]
    rcases le_total (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 1)) (S.w d (ordered_tuple_of_valuation_lt (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (h_loc_24104 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := weight_bound_mono S d h
      rw [h_loc_6260, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← g1, ← lift_compatibility_of_intertwining, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, h_lt_1181, h23], ?_, (h_analytic_40 (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := weight_bound_mono S d h
      rw [a3, h_loc_6260, shifted_commutator_sandwich_eq_zero, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← g1, ← lift_compatibility_of_intertwining, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb h_mem_2364
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, ratio_seventh_bound_transfer S d s r _ _ _ hM hsr (by rw [h_le_3672, hs])
      (by rw [h_mem_2364, hr, hnc, h_loc_6260])⟩
    refine cubic_parameter_estimate S d _ _ (ordered_tuple_of_valuation_lt (S.w d) u 1) (ordered_tuple_of_valuation_lt (S.w d) u 3) Θ h_loc_6292 h2 (h_loc_1941 3)
      (by rw [shifted_commutator_sandwich_eq_zero, g1]) (by rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, lift_compatibility_of_intertwining]) (fun h => (h_loc_24104 (by rw [hnb]; exact h)).1) (h_mem_2364.trans hnc)
  · refine ⟨?_, ratio_seventh_bound_transfer S d s r _ _ _ hM hsr (by rw [pair_eq_code_of_equality, f1, h_le_5097, h23, hs])
      (by rw [h_mem_2364, hr, hnca, h_loc_6260]; exact max_comm _ _)⟩
    rw [f1, map_ring_bifiltration_exp_mul_exp]
    refine cubic_parameter_estimate S d _ _ (ordered_tuple_of_valuation_lt (S.w d) u 3) (ordered_tuple_of_valuation_lt (S.w d) u 1) Θ h_loc_6292 h2 (h_loc_1941 1)
      (by rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, lift_compatibility_of_intertwining]) (by rw [shifted_commutator_sandwich_eq_zero, g1])
      (fun h => by have := (h_analytic_40 (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := h_mem_2364.trans hnca; rwa [map_ring_bifiltration_exp_mul_exp] at h)

theorem universal_derivation_of_orbit_cover_1 : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).wei_121 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = L ∧
      ∀ b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 u, exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)], (C.S y).wei_121 (b 3) = n746359 (C.S y).wei_121 b →
        Θ ≤ (C.S y).wei_121 (b 1 / b 3) ∧ (C.S y).wei_121 ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := h_loc_22023.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨complementary_sum_ratio_bound (C.S y) d u L Θ h_loc_22023.ne hsum hL h_loc_6854 h2 h1,
    complementary_sum_threshold_bound (C.S y) d u L Θ h_loc_22023.ne hsum h_loc_6292 h2 h1⟩

def value_group_endomorphism : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem real_projection_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    value_group_endomorphism γ =
      ((Multiplicative.ofAdd (toLex (eta_100 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold value_group_endomorphism eta_100
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem valuation_bound_monotone : Monotone value_group_endomorphism := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := log_value_mono_of_ne_zero ha hab
  rw [real_projection_of_ne_zero ha, real_projection_of_ne_zero hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem coarsen_eq_self {γ : Γ} (h : sum_109 γ = 0) : value_group_endomorphism γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [real_projection_of_ne_zero h0]
  unfold eta_100
  unfold sum_109 at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem coarsen_max (a b : Γ) :
    value_group_endomorphism (max a b) = max (value_group_endomorphism a) (value_group_endomorphism b) :=
  valuation_bound_monotone.map_max

theorem base_projection_directional_value {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) :
    value_group_endomorphism (S.w d g) = S.wei_121 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← coarsen_eq_self (S.sum_compl_eq_zero_1 g), real_projection_of_ne_zero h1,
    real_projection_of_ne_zero h2, S.size]

theorem log_deriv_div_expanded {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_div_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (b / a) = -exists_integral_adjoint_separator D (a / b) := by
  rw [log_deriv_div_expanded D hb ha, log_deriv_div_expanded D ha hb]
  field_simp
  ring

theorem lambda_swap_pairs_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (exi_116 x) = -lam D x := by
  unfold lam
  exact log_deriv_div_swap D h1 h3

theorem swap_pairs_swap_pairs {F : Type} (x : Fin 4 → F) : exi_116 (exi_116 x) = x := by
  funext i
  fin_cases i <;> rfl

theorem order_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [ordered_tuple_of_valuation_lt, exi_116, h1, h2, swap_apply_def]

theorem tuple_max_eq_nested_max_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ n746359 w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem quad_sup_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem tuple_max_ordered {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (ordered_tuple_of_valuation_lt w' v) = n746359 w v := by
  unfold ordered_tuple_of_valuation_lt
  rw [← Equiv.Perm.coe_mul]
  exact quad_sup_perm w v _

theorem four_max_swap_blocks {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (exi_116 v) = n746359 w v := by
  rw [tuple_max_eq_nested_max_2, tuple_max_eq_nested_max_2]
  exact max_comm _ _

theorem ordered_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : ordered_tuple_of_valuation_lt w v i ≠ 0 := by
  unfold ordered_tuple_of_valuation_lt
  exact h _

theorem valuation_eq_of_add_lt_left_1 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem strict_base_order_lifts {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (weight_bound_mono S d (not_lt.1 hc)) (not_le.2 hgh)

theorem base_max_of_directional_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = n746359 (S.w d) v) : S.wei_121 (v i) = n746359 S.wei_121 v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.wei_121 (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => weight_bound_mono S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem max_seventh_ratio_lt_one {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (h_le_1350 : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have h_lt_328 : 0 < Θ := zero_lt_iff.2 hΘ
  have h_le_5806 : Θ < 1 := lt_of_le_of_lt h_le_1350 h2
  have h_le_8709 : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le h_lt_328 hX) 3
  apply max_lt
  · rw [div_lt_one₀ h_le_8709]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos h_lt_328 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) h_le_5806)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le h_le_5806 (by norm_num)

theorem graded_expansion_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (h_loc_6292 : sum_109 Θ = 0) (hH : GradedOperatorExpansion D (S.w d) (S.δ d) b Θ) (h_mem_2364 : S.w d (b 3) = n746359 (S.w d) b) :
    Θ ≤ S.wei_121 (b 1 / b 3) ∧ S.wei_121 ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.wei_121 (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ max (S.wei_121 2 ^ 7 * Θ ^ 4 / S.wei_121 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH h_mem_2364
  have hw := base_projection_directional_value S d
  have h_ne_zero_973 := coarsen_eq_self h_loc_6292
  refine ⟨?_, ?_, ?_⟩
  · have := valuation_bound_monotone h1
    rwa [h_ne_zero_973, hw] at this
  · have := valuation_bound_monotone h2
    simp only [coarsen_max, map_div₀, map_mul, map_pow, hw, h_ne_zero_973] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := valuation_bound_monotone h3
    simp only [coarsen_max, map_div₀, map_mul, map_pow, hw, h_ne_zero_973] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem equal_value_pair_replacement {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (h_exists_3 : w (b 0) = w (b 1))
    (homogeneous_pred : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * is_term_binary_apply D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ M := by
  unfold is_term_binary_apply lam at *
  simp only [h0, h1, h3] at h homogeneous_pred
  have hx : exists_integral_adjoint_separator D (b 1 / b 0) = -exists_integral_adjoint_separator D (b 0 / b 1) := log_deriv_div_swap D (hb 0) (hb 1)
  have hxy : exists_integral_adjoint_separator D (b 0 / b 3) = exists_integral_adjoint_separator D (b 0 / b 1) + exists_integral_adjoint_separator D (b 1 / b 3) := by
    rw [log_deriv_div_expanded D (hb 0) (hb 3), log_deriv_div_expanded D (hb 0) (hb 1),
      log_deriv_div_expanded D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at homogeneous_pred
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_exists_3, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have h_le_1004 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_exists_3, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, h_le_1004, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize exists_integral_adjoint_separator D (b 0 / b 1) = x at h homogeneous_pred ⊢
  generalize exists_integral_adjoint_separator D (b 1 / b 3) = y at h homogeneous_pred ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 homogeneous_pred)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem log_deriv_affine_ratio {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (h_ne_zero_248 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem equal_valuation_tuple_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (wed_100 : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * is_term_binary_apply D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (exi_116 v 0 / exi_116 v 1 * is_term_binary_apply D (exi_116 v) ^ 7) ≤ M := by
  have e0 : exi_116 v 0 = v 2 := rfl
  have e1 : exi_116 v 1 = v 3 := rfl
  have spe_100 : exi_116 v 3 = v 1 := rfl
  have h_le_4175 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (wed_100 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self h_le_4175]
  have h_loc_4839 : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self h_le_4175]
  have h_loc_20288 : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self h_le_4175]
  unfold is_term_binary_apply lam at hA ⊢
  rw [e0, e1, spe_100]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, h_loc_20288, one_mul, map_pow]
  by_cases hl : exists_integral_adjoint_separator D (v 1 / v 3) = 0
  · rw [log_deriv_div_swap D (wed_100 1) (wed_100 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : exists_integral_adjoint_separator D (v 2 / v 3) / exists_integral_adjoint_separator D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (exists_integral_adjoint_separator D (v 0 / v 1) / exists_integral_adjoint_separator D (v 1 / v 3)) := by
    have := wed_100 0
    have := wed_100 1
    have := wed_100 3
    have polynomial_span_condition_holds : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [polynomial_span_condition_holds]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have h_loc_5483 : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (wed_100 2) (wed_100 3)
    have h_ne_zero_248 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold exists_integral_adjoint_separator; rw [h, zero_div])
    rw [log_deriv_div_swap D (wed_100 1) (wed_100 3), he, h_loc_5483]
    unfold exists_integral_adjoint_separator
    rw [hr]
    exact log_deriv_affine_ratio D _ _ (div_ne_zero (wed_100 0) (wed_100 1)) (div_ne_zero (wed_100 1) (wed_100 3)) hr0 h_ne_zero_248
  have hT : w (exists_integral_adjoint_separator D (v 2 / v 3) / exists_integral_adjoint_separator D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (exists_integral_adjoint_separator D (v 0 / v 1) / exists_integral_adjoint_separator D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, h_loc_20288, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, h_loc_4839, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (exists_integral_adjoint_separator D (v 0 / v 1) / exists_integral_adjoint_separator D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem zero_sum_tuple_estimate_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (eva_108 : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (h_loc_6292 : sum_109 Θ = 0)
    (h_le_1350 : Θ ≤ S.wei_121 2) (hc : S.wei_121 (u 0 + u 1) < n746359 S.wei_121 u)
    (hd : S.w d (u 0 + u 1) < n746359 (S.w d) u) (homogeneous_pred : lam D (ordered_tuple_of_valuation_lt (S.w d) u) ≠ 0)
    (hle_101 : GradedOperatorExpansion D (S.w d) (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) u) Θ)
    (hle_122 : GradedOperatorExpansion D (S.w d) (S.δ d) (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) Θ)
    (h3 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 3) = n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u)) :
    S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 0 / ordered_tuple_of_valuation_lt S.wei_121 u 1 * is_term_binary_apply D (ordered_tuple_of_valuation_lt S.wei_121 u) ^ 7) ≤
      max (S.wei_121 2 ^ 7 * Θ ^ 4 / S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 1 / ordered_tuple_of_valuation_lt S.wei_121 u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.wei_121 2 < 1 := S.small
  have hlo_119 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_loc_20595 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u := by rw [hlo_119, Valuation.map_neg]; exact hc
  have h_lt_1013 : S.w d (u 2 + u 3) < n746359 (S.w d) u := by rw [hlo_119, Valuation.map_neg]; exact hd
  rw [tuple_max_ordered] at h3
  have hn3 : ¬ S.wei_121 (u 3) < S.wei_121 (u 2) := by
    intro hlt
    have hs : ordered_tuple_of_valuation_lt S.wei_121 u 3 = u 2 := by
      unfold ordered_tuple_of_valuation_lt
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.wei_121 (u 2 + u 3) = S.wei_121 (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at h_loc_20595
    exact lt_irrefl _ h_loc_20595
  have h_loc_16769 : ordered_tuple_of_valuation_lt S.wei_121 u 3 = u 3 := by
    unfold ordered_tuple_of_valuation_lt
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [h_loc_16769] at h3
  have h_le_4343 : S.wei_121 (u 2) = S.wei_121 (u 3) :=
    valuation_eq_of_add_lt_left_1 _ (by rw [add_comm, h3]; exact h_loc_20595)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (eva_108 i)
  by_cases hlo_173 : S.w d (u 3) = n746359 (S.w d) u
  · have h_lt_235 : S.w d (u 2) = S.w d (u 3) :=
      valuation_eq_of_add_lt_left_1 _ (by rw [add_comm, hlo_173]; exact h_lt_1013)
    have h_lt_706 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_lt_235]; exact lt_irrefl _
    rcases lt_trichotomy (S.wei_121 (u 0)) (S.wei_121 (u 1)) with hei_103 | hei_103 | hei_103
    · have hn : ¬ S.wei_121 (u 1) < S.wei_121 (u 0) := not_lt.2 hei_103.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (strict_base_order_lifts S d hei_103).le
      have hsA : ordered_tuple_of_valuation_lt S.wei_121 u = u := by unfold ordered_tuple_of_valuation_lt; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : ordered_tuple_of_valuation_lt (S.w d) u = u := by unfold ordered_tuple_of_valuation_lt; rw [if_neg hnd, if_neg h_lt_706]; rfl
      rw [hsB] at hle_101
      rw [hsA]
      exact (graded_expansion_max_bound S d u Θ h_loc_6292 hle_101 hlo_173).2.2
    · have hn : ¬ S.wei_121 (u 1) < S.wei_121 (u 0) := by rw [hei_103]; exact lt_irrefl _
      have hsA : ordered_tuple_of_valuation_lt S.wei_121 u = u := by unfold ordered_tuple_of_valuation_lt; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : ordered_tuple_of_valuation_lt (S.w d) u = u ∘ swap 0 1 :=     by unfold ordered_tuple_of_valuation_lt; rw [if_pos hb, if_neg h_lt_706]; rfl
        rw [hsB] at hle_101 homogeneous_pred
        have h_mem_2364 : S.w d ((u ∘ swap 0 1) 3) = n746359  (S.w d) (u ∘ swap 0 1) := by
          rw [quad_sup_perm]
          simpa [swap_apply_def] using hlo_173
        obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := graded_expansion_max_bound                 S d _ Θ h_loc_6292 hle_101 h_mem_2364
        have hX : S.wei_121 ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.wei_121 (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, hei_103]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 curve_point_vanishing_of_fiber_hypotheses
        exact equal_value_pair_replacement D S.wei_121 u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) eva_108 hei_103 homogeneous_pred (max_seventh_ratio_lt_one hΘ h_le_1350 h2 c1) curve_point_vanishing_of_fiber_hypotheses
      · have hsB : ordered_tuple_of_valuation_lt (S.w d) u = u := by unfold      ordered_tuple_of_valuation_lt; rw [if_neg hb, if_neg h_lt_706]; rfl
        rw [hsB] at hle_101
        exact (graded_expansion_max_bound S d u Θ h_loc_6292          hle_101             hlo_173).2.2
    · have h_ne_168 : S.w d (u 1) < S.w d (u 0) := strict_base_order_lifts S d hei_103
      have hsA : ordered_tuple_of_valuation_lt S.wei_121 u = u ∘ swap 0 1 := by unfold ordered_tuple_of_valuation_lt; rw [if_pos hei_103, if_neg hn3]; rfl
      have hsB : ordered_tuple_of_valuation_lt (S.w d) u = u ∘ swap 0 1 := by unfold ordered_tuple_of_valuation_lt; rw [if_pos h_ne_168, if_neg h_lt_706]; rfl
      rw [hsB] at hle_101
      rw [hsA]
      have h_mem_2364 : S.w d ((u ∘ swap 0 1) 3) = n746359 (S.w d) (u ∘ swap 0 1) := by
        rw [quad_sup_perm]
        simpa [swap_apply_def] using hlo_173
      exact (graded_expansion_max_bound S d _ Θ h_loc_6292 hle_101 h_mem_2364).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = n746359 (S.w d) u := hi.symm
    have h_loc_22019 : S.w d (u 0) = n746359 (S.w d) u ∧ S.w d (u 1) = n746359 (S.w d) u := by
      fin_cases i
      · have h1 := valuation_eq_of_add_lt_left_1 (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := valuation_eq_of_add_lt_left_1 (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := valuation_eq_of_add_lt_left_1 (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact h_lt_1013)
        exact absurd (h1.trans hi') hlo_173
      · exact absurd hi' hlo_173
    have h_ne_zero_861 : S.wei_121 (u 0) = n746359 S.wei_121 u := base_max_of_directional_max S d u 0 h_loc_22019.1
    have hA1 : S.wei_121 (u 1) = n746359 S.wei_121 u := base_max_of_directional_max S d u 1 h_loc_22019.2
    have hn : ¬ S.wei_121 (u 1) < S.wei_121 (u 0) := by rw [h_ne_zero_861, hA1]; exact lt_irrefl _
    have hsA : ordered_tuple_of_valuation_lt S.wei_121 u = u := by unfold ordered_tuple_of_valuation_lt; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : n746359 S.wei_121 u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have h_loc_16738 : S.wei_121 (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have h_loc_12901 : S.wei_121 (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have h_loc_12990 : S.wei_121 (u 2 / u 1) = 1 := by rw [map_div₀, h_le_4343, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [h_loc_22019.1, h_loc_22019.2]; exact lt_irrefl _
    have key : S.wei_121 (exi_116 u 0 / exi_116 u 1 * is_term_binary_apply D (exi_116 u) ^ 7) ≤
        max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.wei_121 ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : ordered_tuple_of_valuation_lt (S.w d) u = u ∘ swap 2 3 := by unfold ordered_tuple_of_valuation_lt; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at hle_122 homogeneous_pred
        have h_mem_2364 : S.w d (exi_116 (u ∘ swap 2 3) 3) = n746359 (S.w d) (exi_116 (u ∘ swap 2 3)) := by
          rw [four_max_swap_blocks, quad_sup_perm]
          simpa [exi_116, swap_apply_def] using h_loc_22019.2
        obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := graded_expansion_max_bound S d            _ Θ h_loc_6292 hle_122 h_mem_2364
        have e0 : exi_116 (u ∘ swap 2 3) 0 = u 3 := by simp [exi_116, swap_apply_def]
        have e1 : exi_116 (u ∘ swap 2 3) 1 = u 2 := by simp [exi_116, swap_apply_def]
        have spe_100 : exi_116 (u ∘ swap 2 3) 3 = u 1 := by simp [exi_116, swap_apply_def]
        rw [e0, e1, spe_100, h_loc_12990, one_pow, div_one] at curve_point_vanishing_of_fiber_hypotheses
        rw [e0, e1, spe_100, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (exi_116 (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [lambda_swap_pairs_of_ne_zero D _ (by simpa                        [swap_apply_def] using eva_108 1)
            (by simpa [swap_apply_def] using eva_108 2)]
          exact neg_ne_zero.2 homogeneous_pred
        have hM : max (S.wei_121 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := max_seventh_ratio_lt_one (X := 1) hΘ h_le_1350              h2 (le_trans h_le_1350 h2.le)
          rwa [one_pow, div_one] at this
        exact equal_value_pair_replacement D S.wei_121 (exi_116 u) (exi_116     (u ∘ swap 2 3))
          (by simp [exi_116, swap_apply_def]) (by simp [exi_116, swap_apply_def])
          (by simp [exi_116, swap_apply_def]) (fun j =>    by fin_cases j <;> exact eva_108 _)
          (by simpa [exi_116] using h_le_4343) hl' hM curve_point_vanishing_of_fiber_hypotheses
      · have hsB : ordered_tuple_of_valuation_lt (S.w d) u = u := by unfold ordered_tuple_of_valuation_lt; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at hle_122
        have h_mem_2364 : S.w d (exi_116 u 3) = n746359 (S.w d) (exi_116 u) := by
          rw [four_max_swap_blocks]
          exact h_loc_22019.2
        obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := graded_expansion_max_bound      S d _ Θ h_loc_6292 hle_122 h_mem_2364
        have e1 : exi_116 u 1 = u 3 := rfl
        have spe_100 : exi_116 u 3 = u 1 := rfl
        have e0 : exi_116 u 0 = u 2 := rfl
        rw [e1, spe_100, h_loc_16738, one_pow, div_one] at curve_point_vanishing_of_fiber_hypotheses
        rw [e0, e1, spe_100] at c2
        exact ⟨curve_point_vanishing_of_fiber_hypotheses, c2⟩
    have wed_100 := equal_valuation_tuple_bound D S.wei_121 (exi_116 u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact eva_108 _)
      (show S.wei_121 (u 2) = S.wei_121 (u 1) by rw [h_le_4343, h3, hA1])
      (show S.wei_121 (u 3) = S.wei_121 (u 1) by rw [h3, hA1])
      (show S.wei_121 (u 0) = S.wei_121 (u 1) by rw [h_ne_zero_861, hA1]) key.1 key.2
    rw [swap_pairs_swap_pairs] at wed_100
    rw [h_loc_12901, one_pow, div_one]
    exact wed_100

theorem universal_derivation_of_local_bound : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).wei_121 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 u, exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)], (C.S y).wei_121 (b 3) = n746359 (C.S y).wei_121 b →
        (C.S y).wei_121 (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ max ((C.S y).wei_121 2 ^ 7 * Θ ^ 4 / (C.S y).wei_121 (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hE := directional_one_of_threshold hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  obtain ⟨h_loc_13903, h_diff_20, hle_101, hle_122⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_loc_22023.eq
    rwa [Fin.sum_univ_four] at this
  have eva_108 := h_loc_22023.ne
  have homogeneous_pred : lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← h_loc_13903, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact zero_sum_tuple_estimate_1 (C.S y) d u Θ hsum eva_108 hΘ h_loc_6292 h2 hE.1 h_diff_20 homogeneous_pred hle_101 hle_122 h3
  · have hlo_119 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := zero_sum_tuple_estimate_1 (C.S y) d                   (exi_116 u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact eva_108 _) hΘ h_loc_6292 h2
      (by
        show (C.S y).wei_121 (u 2 + u 3) < _
        rw [hlo_119, Valuation.map_neg, four_max_swap_blocks]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [hlo_119, Valuation.map_neg, four_max_swap_blocks]
        exact h_diff_20)
      (by
        rw [order_swap_pairs, lambda_swap_pairs_of_ne_zero                       D _
          (ordered_ne_zero _ u eva_108 1) (ordered_ne_zero         _ u eva_108 3)]
        exact neg_ne_zero.2 homogeneous_pred)
      (by rw [order_swap_pairs]; exact                      hle_122)
      (by rw [order_swap_pairs, swap_pairs_swap_pairs];                   exact hle_101)
      (by rw [order_swap_pairs]; exact                      h3)
    rw [order_swap_pairs] at hm
    exact hm

theorem weighted_estimate_map_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem weighted_deriv_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem valuation_delta_sum_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have spe_100 := h2 _ _ hx hy
  have finite_prime_condition_of_max_valuation_diff := weighted_deriv_one_le h
  rw [hs, weighted_estimate_map_zero h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) spe_100) finite_prime_condition_of_max_valuation_diff
  rw [Valuation.map_neg]; exact e1

theorem integral_adjoint_separator_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symbol_mul_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (exists_integral_adjoint_separator D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * exists_integral_adjoint_separator D k := by
    unfold symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem valuation_symbol_one_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (exists_integral_adjoint_separator D k) := by
  have e : symbol D δ 1 k = δ 1 * exists_integral_adjoint_separator D k := by
    unfold symbol exists_integral_adjoint_separator
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (weighted_deriv_one_le h) le_rfl

theorem symbol_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem symbol_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem automorphy_change_delta_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (exists_norm_reduction : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ' g k - sec_103 D δ g k) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => exists_norm_reduction (by rw [h, map_zero])
  have e : sec_103 D δ' g k - sec_103 D δ g k = ((δ' g - δ g - φ * D g) / g * exists_integral_adjoint_separator D k -
      (δ' k - δ k - φ * D k) / k * exists_integral_adjoint_separator D g) / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem delta_perturbation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (exists_norm_reduction : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0) :
    w (eval_to_adjoin D δ' v - eval_to_adjoin D δ v) ≤ max 1 (w (is_term_binary_apply D v)) := by
  unfold eval_to_adjoin is_term_binary_apply lam
  by_cases hl : exists_integral_adjoint_separator D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (exists_integral_adjoint_separator D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (automorphy_change_delta_bound D φ exists_norm_reduction hc (div_ne_zero (wed_100 0) (wed_100 1))
    (div_ne_zero (wed_100 1) (wed_100 3))).trans (max_le ?_ ?_)
  · calc w (exists_integral_adjoint_separator D (v 0 / v 1)) = w (exists_integral_adjoint_separator D (v 0 / v 1)) / w (exists_integral_adjoint_separator D (v 1 / v 3)) *
          w (exists_integral_adjoint_separator D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (exists_integral_adjoint_separator D (v 1 / v 3)) = 1 * w (exists_integral_adjoint_separator D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem swap_first_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    (v v' : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (is_term_binary_apply D v) < 1) : w (eval_to_adjoin D δ v) ≤ max 1 (w (eval_to_adjoin D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => exists_norm_reduction (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (wed_100 0) (wed_100 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (wed_100 1) (wed_100 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have prime_bound_of_valuation_reduction : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (wed_100 1)]
  unfold eval_to_adjoin lam at ⊢
  unfold is_term_binary_apply lam at ht
  rw [eg, prime_bound_of_valuation_reduction]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : exists_integral_adjoint_separator D k = 0
  · simp [hl]
  have hp : 0 < w (exists_integral_adjoint_separator D k) := (Valuation.pos_iff w).2 hl
  have hgk := integral_adjoint_separator_mul D hg hk
  have polynomial_growth_of_matrix_bounds : w (exists_integral_adjoint_separator D g) < w (exists_integral_adjoint_separator D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have h_loc_18875 : w (exists_integral_adjoint_separator D (g * k)) = w (exists_integral_adjoint_separator D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right polynomial_growth_of_matrix_bounds
  have h_ne_zero_480 : exists_integral_adjoint_separator D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at h_loc_18875; exact hl ((Valuation.zero_iff w).1 h_loc_18875.symm)
  have A1 := symbol_mul_error_bound D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := valuation_symbol_one_le D h (g * k)
  have root_pairing_trichotomy_2 := symbol_mul_error_bound D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [symbol_self, symbol_swap D δ k g] at root_pairing_trichotomy_2
  have odd_box_size_mul_square : sec_103 D δ g k + sec_103 D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold sec_103
    rw [symbol_swap D δ g (g * k)]
    ring
  have hE : w (sec_103 D δ g k + sec_103 D δ g⁻¹ (g * k)) ≤ w (exists_integral_adjoint_separator D k) := by
    rw [odd_box_size_mul_square, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (exists_integral_adjoint_separator D (g * k)) ≤ w 2 * w (exists_integral_adjoint_separator D k) := by rw [h_loc_18875]
    have hc : w 2 * w (exists_integral_adjoint_separator D g) ≤ w 2 * w (exists_integral_adjoint_separator D k) := mul_le_mul' le_rfl polynomial_growth_of_matrix_bounds.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (root_pairing_trichotomy_2.trans hc)
  have eq : sec_103 D δ g k / exists_integral_adjoint_separator D k = (sec_103 D δ g k + sec_103 D δ g⁻¹ (g * k)) / exists_integral_adjoint_separator D k -
      sec_103 D δ g⁻¹ (g * k) / exists_integral_adjoint_separator D (g * k) * (exists_integral_adjoint_separator D (g * k) / exists_integral_adjoint_separator D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (exists_integral_adjoint_separator D (g * k)), h_loc_18875, div_self hp.ne', mul_one]

theorem zero_sum_tuple_estimate_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (is_term_binary_apply D v) ≤ 1) :
    w (eval_to_adjoin D δ v) ≤ max 1 (w (eval_to_adjoin D δ (exi_116 v))) ∧
      w (eval_to_adjoin D δ (exi_116 v)) ≤ max 1 (w (eval_to_adjoin D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => exists_norm_reduction (by rw [h, map_zero])
  have complex_linear_part_basis : eval_to_adjoin D δ (exi_116 v) = sec_103 D δ (v 2 / v 3) (v 3 / v 1) / exists_integral_adjoint_separator D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (wed_100 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [wed_100 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (wed_100 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (wed_100 0) (wed_100 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (wed_100 1) (wed_100 3)
  have h_loc_8439 : v 2 / v 3 ≠ 0 := div_ne_zero (wed_100 2) (wed_100 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have coordinate_height_bound_one := hw 2
  unfold is_term_binary_apply lam at ht
  rw [complex_linear_part_basis]
  unfold eval_to_adjoin lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at h_loc_8439 coordinate_height_bound_one hs' ht ⊢
  have h_loc_16264 : exists_integral_adjoint_separator D y⁻¹ = -exists_integral_adjoint_separator D y := by
    have := integral_adjoint_separator_mul D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : exists_integral_adjoint_separator D 1 = 0 := by unfold exists_integral_adjoint_separator; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [h_loc_16264]
  by_cases hl : exists_integral_adjoint_separator D y = 0
  · simp [hl]
  have hp : 0 < w (exists_integral_adjoint_separator D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := integral_adjoint_separator_mul D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (exists_integral_adjoint_separator D x) ≤ w (exists_integral_adjoint_separator D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (exists_integral_adjoint_separator D z) ≤ w (exists_integral_adjoint_separator D y) := by
    have specialize_integer_variables : exists_integral_adjoint_separator D z = -(x * exists_integral_adjoint_separator D x + y * exists_integral_adjoint_separator D y) / z := by
      unfold exists_integral_adjoint_separator; field_simp; linear_combination hD
    rw [specialize_integer_variables, map_div₀, coordinate_height_bound_one, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have vector_submodule_of_matrix := symbol_mul_error_bound D h hx0 (inv_ne_zero hy0) hy0
  have differential_field_condition_11 := symbol_mul_error_bound D h hy0 (inv_ne_zero hy0) hy0
  have block_matrix_data := symbol_mul_error_bound D h hy0 (inv_ne_zero hy0) h_loc_8439
  rw [mul_inv_cancel₀ hy0, symbol_self] at differential_field_condition_11
  rw [mul_inv_cancel₀ hy0] at block_matrix_data
  have S1 := valuation_symbol_one_le D h y
  have paired_coordinate_locus_1 := valuation_symbol_one_le D h z
  have coordinate_norm_bound_1 : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * exists_integral_adjoint_separator D y := by
    have hne_103 : D x = -D y - D z := by linear_combination hD
    unfold symbol exists_integral_adjoint_separator
    rw [hne_103]
    field_simp
    ring
  have finsupp_identity : w ((δ x + δ y + δ z) * exists_integral_adjoint_separator D y) ≤ w 2 * w (exists_integral_adjoint_separator D y) := by
    rw [map_mul]
    exact mul_le_mul' (valuation_delta_sum_le_two h hs' hx1.le hy1.le coordinate_height_bound_one.le) le_rfl
  have projection_relations_vanish : x * (sec_103 D δ (x * y⁻¹) y / exists_integral_adjoint_separator D y) + z * (sec_103 D δ z y⁻¹ / -exists_integral_adjoint_separator D y) =
      ((δ x + δ y + δ z) * exists_integral_adjoint_separator D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * exists_integral_adjoint_separator D y) := by
    rw [← coordinate_norm_bound_1]
    unfold sec_103
    rw [symbol_swap D δ z y⁻¹, symbol_swap D δ y z]
    field_simp
    ring
  have hR : w (x * (sec_103 D δ (x * y⁻¹) y / exists_integral_adjoint_separator D y) + z * (sec_103 D δ z y⁻¹ / -exists_integral_adjoint_separator D y)) ≤ 1 := by
    rw [projection_relations_vanish, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 exists_norm_reduction) hp),
      map_mul]
    have hb : w 2 * w (exists_integral_adjoint_separator D z) ≤ w 2 * w (exists_integral_adjoint_separator D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (exists_integral_adjoint_separator D y) → w (x * t) ≤ w 2 * w (exists_integral_adjoint_separator D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have h_le_1494 : ∀ t, w t ≤ w 2 * w (exists_integral_adjoint_separator D y) → w (z * t) ≤ w 2 * w (exists_integral_adjoint_separator D y) := fun t ht' => by
      rw [map_mul, coordinate_height_bound_one, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le finsupp_identity
      (hxm _ vector_submodule_of_matrix)) (hxm _ S1)) (hxm _ differential_field_condition_11)) (h_le_1494 _ (paired_coordinate_locus_1.trans hb))) (h_le_1494 _ (block_matrix_data.trans hb))
  constructor
  · have ex : sec_103 D δ (x * y⁻¹) y / exists_integral_adjoint_separator D y = x⁻¹ * ((x * (sec_103 D δ (x * y⁻¹) y / exists_integral_adjoint_separator D y) +
        z * (sec_103 D δ z y⁻¹ / -exists_integral_adjoint_separator D y)) - z * (sec_103 D δ z y⁻¹ / -exists_integral_adjoint_separator D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, coordinate_height_bound_one, one_mul]
  · have specialize_integer_variables : sec_103 D δ z y⁻¹ / -exists_integral_adjoint_separator D y = z⁻¹ * ((x * (sec_103 D δ (x * y⁻¹) y / exists_integral_adjoint_separator D y) +
        z * (sec_103 D δ z y⁻¹ / -exists_integral_adjoint_separator D y)) - x * (sec_103 D δ (x * y⁻¹) y / exists_integral_adjoint_separator D y)) := by
      field_simp; ring
    rw [specialize_integer_variables, map_mul, map_inv₀, coordinate_height_bound_one, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem log_deriv_inv_eq_neg_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  have := integral_adjoint_separator_mul D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : exists_integral_adjoint_separator D 1 = 0 := by unfold exists_integral_adjoint_separator; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem log_delta_perturbation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (exists_norm_reduction : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    (ht : w (is_term_binary_apply D v) ≤ 1) (hd : w (eval_to_adjoin D δ' v) ≤ 1) : w (eval_to_adjoin D δ v) ≤ 1 := by
  have h1 := delta_perturbation_estimate D φ exists_norm_reduction hc v wed_100
  rw [max_eq_left ht] at h1
  have e : eval_to_adjoin D δ v = eval_to_adjoin D δ' v - (eval_to_adjoin D δ' v - eval_to_adjoin D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem tuple_perturbation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : WeightedFiberEstimate 2 w δ) (φ : F)
    (exists_norm_reduction : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (wed_100 : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (is_term_binary_apply D v) < 1) (hd : w (eval_to_adjoin D δ' v') ≤ 1) : w (eval_to_adjoin D δ v) ≤ 1 := by
  by_cases hl : exists_integral_adjoint_separator D (v 1 / v 3) = 0
  · unfold eval_to_adjoin lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (exists_integral_adjoint_separator D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (wed_100 0) (wed_100 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (wed_100 1) (wed_100 3)
  have polynomial_growth_of_matrix_bounds : w (exists_integral_adjoint_separator D (v 0 / v 1)) < w (exists_integral_adjoint_separator D (v 1 / v 3)) := by
    unfold is_term_binary_apply lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (is_term_binary_apply D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have prime_bound_of_valuation_reduction : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (wed_100 1)]
    unfold is_term_binary_apply lam
    rw [eg, prime_bound_of_valuation_reduction, log_deriv_inv_eq_neg_1 D hg, integral_adjoint_separator_mul D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right polynomial_growth_of_matrix_bounds]
    exact (div_le_one₀ hp).2 polynomial_growth_of_matrix_bounds.le
  have hj' := log_delta_perturbation_bound D φ exists_norm_reduction hc v' hv' ht' hd
  exact (swap_first_pair_identity D h exists_norm_reduction v v' wed_100 h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem mul_jacobian_pow_le {a j differentiable_at_jacobian_det t c : Γ} (hj : j ≤ max differentiable_at_jacobian_det (max 1 t))
    (hA : a ^ 2 * differentiable_at_jacobian_det ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem sq_le_seventh_of_max_bound {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have h_le_5806 : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) h_le_5806
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have h_le_4737 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans h_le_4737)
    _ = two ^ 7 := mul_one _

theorem directional_weighted_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * eval_to_adjoin D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.wei_121 ((v 0 / v 1) ^ 2 * eval_to_adjoin D δ v ^ 14) ≤ max (S.wei_121 2 ^ 7) (S.wei_121 (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact weight_bound_mono S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact weight_bound_mono S d h)

theorem directional_pair_comparison_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.wei_121 (v 0) = S.wei_121 (v 1)) (h21 : S.wei_121 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * eval_to_adjoin D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.wei_121 (eval_to_adjoin D δ v) ≤ 1 := by
  have h' := directional_weighted_power_bound S d δ v h
  have e1 : S.wei_121 (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem dyadic_ratio_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * is_term_binary_apply D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (is_term_binary_apply D v) < 1 := by
  have h := sq_le_seventh_of_max_bound hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (is_term_binary_apply D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem base_dyadic_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (v : Fin 4 → F) (wed_100 : ∀ i, v i ≠ 0)
    {Θ : Γ} (exists_norm_reduction : S.wei_121 2 ≠ 0) (h21 : S.wei_121 2 < 1) (h1 : Θ ≤ S.wei_121 (v 1 / v 3))
    (h2 : Θ ≤ S.wei_121 2) (h0 : Θ ≠ 0)
    (hG : S.wei_121 (v 0 / v 1 * is_term_binary_apply D v ^ 7) ≤
      max (S.wei_121 2 ^ 7 * Θ ^ 4 / S.wei_121 (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * eval_to_adjoin D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.wei_121 ((v 0 / v 1) ^ 2 * eval_to_adjoin D S.δ0 v ^ 14) ≤ max (S.wei_121 2 ^ 7) (S.wei_121 (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := directional_weighted_power_bound S d (S.δ d) v hd
  have hT := sq_le_seventh_of_max_bound hG h1 h2 h0 h21
  have hj := delta_perturbation_estimate D φ exists_norm_reduction hc v wed_100
  have hj' : S.wei_121 (eval_to_adjoin D S.δ0 v) ≤ max (S.wei_121 (eval_to_adjoin D (S.δ d) v)) (max 1 (S.wei_121 (is_term_binary_apply D v))) := by
    have e : eval_to_adjoin D S.δ0 v = eval_to_adjoin D (S.δ d) v - (eval_to_adjoin D (S.δ d) v - eval_to_adjoin D S.δ0 v) := by ring
    rw [e]
    exact (S.wei_121.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact mul_jacobian_pow_le hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem scaled_fourteenth_power_bound {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (eval_to_adjoin D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * eval_to_adjoin D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem tuple_value_comp_surjective {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : n746359 w (v ∘ f) = n746359 w v := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem swap_blocks_eq_comp_1 {F : Type} (v : Fin 4 → F) :
    exi_116 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem max_valuation_swap_blocks {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    n746359 w (exi_116 v) = n746359 w v := by
  rw [swap_blocks_eq_comp_1]
  exact tuple_value_comp_surjective w v _ (by decide)

theorem valuation_le_tuple_max {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ n746359 w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem valuation_eq_of_add_lt_left {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem direction_lt_of_base_lt_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (weight_bound_mono S d (not_lt.1 hc)) (not_le.2 hgh)

theorem ordered_tuple_eq_self_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hei_103 : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : ordered_tuple_of_valuation_lt w u = u := by
  unfold ordered_tuple_of_valuation_lt; rw [if_neg hei_103, if_neg h23]; rfl

theorem ordering_eq_swap_first_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hei_103 : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : ordered_tuple_of_valuation_lt w u = u ∘ swap 0 1 := by
  unfold ordered_tuple_of_valuation_lt; rw [if_pos hei_103, if_neg h23]; rfl

theorem ordered_tuple_eq_swap_last {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hei_103 : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : ordered_tuple_of_valuation_lt w u = u ∘ swap 2 3 := by
  unfold ordered_tuple_of_valuation_lt; rw [if_neg hei_103, if_pos h23]; rfl

theorem ordered_tuple_last_of_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : ordered_tuple_of_valuation_lt w u 3 = u 3 := by
  unfold ordered_tuple_of_valuation_lt; rw [if_neg h23]; split_ifs <;> rfl

theorem ordered_tuple_last_of_lt {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : ordered_tuple_of_valuation_lt w u 3 = u 2 := by
  unfold ordered_tuple_of_valuation_lt; rw [if_pos h23]; split_ifs <;> rfl

theorem swap_pairs_comm_order {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ordered_tuple_of_valuation_lt w (exi_116 u) = exi_116 (ordered_tuple_of_valuation_lt w u) := by
  have e0 : exi_116 u 0 = u 2 := rfl
  have e1 : exi_116 u 1 = u 3 := rfl
  have e2 : exi_116 u 2 = u 0 := rfl
  have spe_100 : exi_116 u 3 = u 1 := rfl
  unfold ordered_tuple_of_valuation_lt
  rw [e0, e1, e2, spe_100]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem swap_pairs_involutive_2 {F : Type} (v : Fin 4 → F) : exi_116 (exi_116 v) = v := by
  funext i; fin_cases i <;> rfl

theorem directional_zero_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (exists_norm_reduction : S.wei_121 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (h_le_1350 : Θ ≤ S.wei_121 2) (hc0 : S.wei_121 (u 2 + u 3) < n746359 S.wei_121 u)
    (h_ne_168 : S.w d (u 0 + u 1) < n746359 (S.w d) u) (h_loc_7721 : S.w d (u 2 + u 3) < n746359 (S.w d) u)
    (h_loc_20960 : GradedOperatorExpansion D (S.w d) (S.δ d) (ordered_tuple_of_valuation_lt (S.w d) u) Θ)
    (h_loc_20868 : GradedOperatorExpansion D (S.w d) (S.δ d) (exi_116 (ordered_tuple_of_valuation_lt (S.w d) u)) Θ)
    (hG : ∀ b ∈ [ordered_tuple_of_valuation_lt S.wei_121 u, exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)], S.wei_121 (b 3) = n746359 S.wei_121 b →
      S.wei_121 (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ max (S.wei_121 2 ^ 7 * Θ ^ 4 / S.wei_121 (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [ordered_tuple_of_valuation_lt S.wei_121 u, exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)], S.wei_121 (b 3) = n746359 S.wei_121 b →
      Θ ≤ S.wei_121 (b 1 / b 3))
    (h_loc_12449 : S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 3) = n746359 S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u)) :
    S.wei_121 ((ordered_tuple_of_valuation_lt S.wei_121 u 0 / ordered_tuple_of_valuation_lt S.wei_121 u 1) ^ 2 * eval_to_adjoin D S.δ0 (ordered_tuple_of_valuation_lt S.wei_121 u) ^ 14) ≤
      max (S.wei_121 2 ^ 7) (S.wei_121 (ordered_tuple_of_valuation_lt S.wei_121 u 0 / ordered_tuple_of_valuation_lt S.wei_121 u 1) ^ 2) := by
  have h21 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : WeightedFiberEstimate 2 S.wei_121 S.δ0 := S.mul_vec_projection
  have hco_100 := hG _ (by simp) h_loc_12449
  have hFc := hF _ (by simp) h_loc_12449
  have h_le_2568 := hG (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) (by simp)
  have hFa := hF (exi_116 (ordered_tuple_of_valuation_lt S.wei_121 u)) (by simp)
  have h_loc_12125 : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have h_lt_463 : ¬ S.wei_121 (u 3) < S.wei_121 (u 2) := by
    intro hP
    rw [ordered_tuple_last_of_lt _ _ hP, ordered_tuple_of_valuation_lt, tuple_value_comp_surjective _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at h_loc_12449
    rw [S.wei_121.map_add_eq_of_lt_left hP, h_loc_12449] at hc0
    exact lt_irrefl _ hc0
  have h_le_2638 : S.wei_121 (u 3) = n746359 S.wei_121 u := by
    have := h_loc_12449
    rw [ordered_tuple_last_of_le _ _ h_lt_463, ordered_tuple_of_valuation_lt, tuple_value_comp_surjective _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have h_lt_1297 : S.wei_121 (u 2) = S.wei_121 (u 3) := by
    apply valuation_eq_of_add_lt_left S.wei_121 (a := u 3)
    rw [add_comm, h_le_2638]; exact hc0
  by_cases hfd : S.w d (u 3) = n746359 (S.w d) u
  ·
    have h_loc_17252 : S.w d (u 2) = S.w d (u 3) := by
      apply valuation_eq_of_add_lt_left (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact h_loc_7721
    have h_lt_734 : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_loc_17252]; exact lt_irrefl _
    by_cases h_loc_21415 : S.wei_121 (u 1) < S.wei_121 (u 0)
    · have h_loc_19982 := direction_lt_of_base_lt_1 S d h_loc_21415
      rw [ordering_eq_swap_first_pair _ _ h_loc_21415 h_lt_463] at hco_100 hFc ⊢
      rw [ordering_eq_swap_first_pair _ _ h_loc_19982 h_lt_734] at h_loc_20960
      have hd := (h_loc_20960 (by
        rw [tuple_value_comp_surjective _ _ _ (h_loc_12125 0 1)]; exact hfd)).2.2.2.1
      exact base_dyadic_estimate S d _ (fun i => hu _) exists_norm_reduction h21 hFc h_le_1350 hΘ hco_100 hd
    · rw [ordered_tuple_eq_self_1 _ _ h_loc_21415 h_lt_463] at hco_100 hFc ⊢
      by_cases h_loc_19982 : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.wei_121 (u 0) = S.wei_121 (u 1) := by
          rcases lt_trichotomy (S.wei_121 (u 0)) (S.wei_121 (u 1)) with hl | he | hg
          · exact absurd (direction_lt_of_base_lt_1 S d hl) (not_lt.2 h_loc_19982.le)
          · exact he
          · exact absurd hg h_loc_21415
        rw [ordering_eq_swap_first_pair _ _ h_loc_19982 h_lt_734] at h_loc_20960
        have hd := (h_loc_20960 (by
          rw [tuple_value_comp_surjective _ _ _ (h_loc_12125 0 1)]; exact hfd)).2.2.2.1
        have hj := directional_pair_comparison_1 S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.wei_121 (u 1) = S.wei_121 (u 0) from he.symm) h21 hd
        have ht := dyadic_ratio_lower_bound u (hu 1) he h21 hFc h_le_1350 hΘ hco_100
        exact scaled_fourteenth_power_bound u (tuple_perturbation_comparison D hap φ exists_norm_reduction hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [ordered_tuple_eq_self_1 _ _ h_loc_19982 h_lt_734] at h_loc_20960
        have hd := (h_loc_20960 hfd).2.2.2.1
        exact base_dyadic_estimate S d _ hu exists_norm_reduction h21 hFc h_le_1350 hΘ hco_100 hd
  ·
    have h_loc_9222 : S.w d (u 0) = n746359 (S.w d) u ∧ S.w d (u 1) = n746359 (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : n746359 (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := valuation_eq_of_add_lt_left (S.w d) (a := u 0) (b := u 1)
          (by rw [← show n746359 (S.w d) u = S.w d (u 0) from hi']; exact h_ne_168)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := valuation_eq_of_add_lt_left (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show n746359 (S.w d) u = S.w d (u 1) from hi']; exact h_ne_168)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := valuation_eq_of_add_lt_left (S.w d) (a := u 2) (b := u 3)
          (by rw [← show n746359 (S.w d) u = S.w d (u 2) from hi']; exact h_loc_7721)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have center_eq_comap_1 : ∀ i, S.wei_121 (u i) = S.wei_121 (u 3) := by
      have h_le_6874 : ∀ j, S.wei_121 (u j) ≤ S.wei_121 (u 3) := fun j => h_le_2638 ▸ valuation_le_tuple_max _ _ j
      have has_independent_restrictions : ∀ j, S.w d (u j) = n746359 (S.w d) u → S.wei_121 (u j) = S.wei_121 (u 3) := fun j hj =>
        le_antisymm (h_le_6874 j) (weight_bound_mono S d
          (hj ▸ valuation_le_tuple_max (S.w d) u 3))
      intro i; fin_cases i
      · exact has_independent_restrictions 0 h_loc_9222.1
      · exact has_independent_restrictions 1 h_loc_9222.2
      · exact h_lt_1297
      · rfl
    have h_loc_21415 : ¬ S.wei_121 (u 1) < S.wei_121 (u 0) := by
      rw [center_eq_comap_1 0, center_eq_comap_1 1]; exact lt_irrefl _
    have h_loc_19982 : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [h_loc_9222.1, h_loc_9222.2]; exact lt_irrefl _
    rw [ordered_tuple_eq_self_1 _ _ h_loc_21415 h_lt_463] at hco_100 hFc h_le_2568 hFa ⊢
    have period_pairing_add_left_1 : S.wei_121 (exi_116 u 3) = n746359 S.wei_121 (exi_116 u) := by
      rw [max_valuation_swap_blocks, ← h_le_2638]; exact center_eq_comap_1 1
    have h_le_888 := h_le_2568 period_pairing_add_left_1
    have h_loc_5270 := hFa period_pairing_add_left_1
    have h_loc_19294 : S.wei_121 (u 0) = S.wei_121 (u 1) := (center_eq_comap_1 0).trans (center_eq_comap_1 1).symm
    have global_bound_of_local_estimates := dyadic_ratio_lower_bound (exi_116 u) (hu 3) h_lt_1297 h21 h_loc_5270 h_le_1350 hΘ h_le_888
    have htu := dyadic_ratio_lower_bound u (hu 1) h_loc_19294 h21 hFc h_le_1350 hΘ hco_100
    suffices h_ne_28 : S.wei_121 (eval_to_adjoin D S.δ0 (exi_116 u)) ≤ 1 by
      refine scaled_fourteenth_power_bound u ?_
      exact ((zero_sum_tuple_estimate_2 D hap exists_norm_reduction u hu hs center_eq_comap_1 htu.le).1).trans (max_le le_rfl h_ne_28)
    by_cases h_lt_734 : S.w d (u 3) < S.w d (u 2)
    · rw [ordered_tuple_eq_swap_last _ _ h_loc_19982 h_lt_734] at h_loc_20868
      have hd := (h_loc_20868 (by
        rw [max_valuation_swap_blocks, tuple_value_comp_surjective _ _ _ (h_loc_12125 2 3)]
        exact h_loc_9222.2)).2.2.2.1
      have hj := directional_pair_comparison_1 S d (S.δ d) (exi_116 (u ∘ swap 2 3)) (hu _)
        (show S.wei_121 (u 3) = S.wei_121 (u 2) from h_lt_1297.symm) h21 hd
      exact tuple_perturbation_comparison D hap φ exists_norm_reduction hc (exi_116 u) (exi_116 (u ∘ swap 2 3))
        (fun i => by
        rw [swap_blocks_eq_comp_1]; exact hu _) (fun i => by
        rw [swap_blocks_eq_comp_1]; exact hu _) rfl rfl rfl global_bound_of_local_estimates hj
    · rw [ordered_tuple_eq_self_1 _ _ h_loc_19982 h_lt_734] at h_loc_20868
      have hd := (h_loc_20868 (by rw [max_valuation_swap_blocks]; exact h_loc_9222.2)).2.2.2.1
      have hj := directional_pair_comparison_1 S d (S.δ d) (exi_116 u) (hu _)
        (show S.wei_121 (u 2) = S.wei_121 (u 3) from h_lt_1297) h21 hd
      exact log_delta_perturbation_bound D φ exists_norm_reduction hc (exi_116 u) (fun i => by
        rw [swap_blocks_eq_comp_1]; exact hu _) global_bound_of_local_estimates.le hj

theorem universal_directional_bound : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).wei_121 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 u, exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)], (C.S y).wei_121 (b 3) = n746359 (C.S y).wei_121 b →
        (C.S y).wei_121 ((b 0 / b 1) ^ 2 * eval_to_adjoin D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).wei_121 2 ^ 7) ((C.S y).wei_121 (b 0 / b 1) ^ 2) := by
  intro h_loc_20603 hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1 b hb h3
  have hE := directional_one_of_threshold h_loc_20603 hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have h_mem_1663 := universal_derivation_of_orbit_cover_1 h_loc_20603 hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have h_le_5658 := universal_derivation_of_local_bound h_loc_20603 hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  obtain ⟨-, h_ne_168, hle_101, hle_122⟩ := h1
  have hu := h_loc_22023.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := h_loc_22023.eq; rwa [Fin.sum_univ_four] at this
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_norm_reduction : (C.S y).wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_loc_7101
  have h_mem_1088 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).wei_121 (u 2 + u 3) < n746359 (C.S y).wei_121 u := by
    rw [h_mem_1088, Valuation.map_neg]; exact hE.1
  have h_loc_7721 : (C.S y).w d (u 2 + u 3) < n746359 ((C.S y).w d) u := by
    rw [h_mem_1088, Valuation.map_neg]; exact h_ne_168
  have hF' := fun b hb h => (h_mem_1663.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact directional_zero_sum_bound (C.S y) d u hu hsum exists_norm_reduction hΘ h2 hc0 h_ne_168 h_loc_7721 hle_101 hle_122 h_le_5658 hF' h3
  · have hua : ∀ i, exi_116 u i ≠ 0 := fun i => by rw [swap_blocks_eq_comp_1]; exact hu _
    have hsa : exi_116 u 0 + exi_116 u 1 + exi_116 u 2 + exi_116 u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have h_lt_495 : (C.S y).wei_121 (exi_116 u 2 + exi_116 u 3) < n746359 (C.S y).wei_121 (exi_116 u) := by
      rw [max_valuation_swap_blocks]; exact hE.1
    have h_lt_667 : (C.S y).w d (exi_116 u 0 + exi_116 u 1) < n746359 ((C.S y).w d) (exi_116 u) := by
      rw [max_valuation_swap_blocks]; exact h_loc_7721
    have h_lt_312 : (C.S y).w d (exi_116 u 2 + exi_116 u 3) < n746359 ((C.S y).w d) (exi_116 u) := by
      rw [max_valuation_swap_blocks]; exact h_ne_168
    have hmem : ∀ b, b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 (exi_116 u), exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 (exi_116 u))] →
        b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 u, exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)] := by
      intro b hb
      rw [swap_pairs_comm_order, swap_pairs_involutive_2] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := directional_zero_sum_bound (C.S y) d (exi_116 u) hua hsa exists_norm_reduction hΘ h2 h_lt_495 h_lt_667 h_lt_312
      (by rw [swap_pairs_comm_order]; exact hle_122)
      (by rw [swap_pairs_comm_order, swap_pairs_involutive_2]; exact hle_101)
      (fun b hb => h_le_5658 b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [swap_pairs_comm_order]; exact h3)
    rwa [swap_pairs_comm_order] at this

theorem directional_eq_base_of_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) (h : sum_109 (S.w d g) = 0) :
    S.w d g = S.wei_121 g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.wei_121).2 hg
  exact le_antisymm (le_of_multiplier_le_1 h1 h0 h (S.sum_compl_eq_zero_1 g) (S.size d g).le)
    (le_of_multiplier_le_1 h0 h1 (S.sum_compl_eq_zero_1 g) h (S.size d g).ge)

theorem direction_two_eq_base_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  apply directional_eq_base_of_order_zero
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem lt_of_log_lt_4 {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  by_contra hc
  exact absurd (log_value_mono_of_ne_zero hy (not_lt.1 hc)) (not_le.2 h)

theorem direction_strict_mono_of_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply lt_of_log_lt_4 ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (le_of_multiplier_le_1 ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.sum_compl_eq_zero_1 h) (S.sum_compl_eq_zero_1 g) (not_lt.1 hc)) (not_le.2 hgh)

theorem div_le_div_right_2 {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem le_of_div_le_div_right {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem base_strict_comparison_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : w_arith.LevelSeven_1.o153732 D S.wei_121 u < w_arith.LevelSeven_1.f670928 D S.wei_121 u) :
    w_arith.LevelSeven_1.o153732 D (S.w d) u < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
  unfold w_arith.LevelSeven_1.f670928 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : n746359 (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, w_arith.LevelSeven_1.pp D S.wei_121 u i j < w_arith.LevelSeven_1.pp D S.wei_121 u c.1 c.2 →
      w_arith.LevelSeven_1.pp D (S.w d) u i j < w_arith.LevelSeven_1.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold w_arith.LevelSeven_1.pp at hij ⊢
    have h1 : S.wei_121 (u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) <
        S.wei_121 (u c.1 * u c.2 * exists_integral_adjoint_separator D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (div_le_div_right_2 (n746359 S.wei_121 u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := direction_strict_mono_of_base S d h1
    by_contra hle
    exact absurd (le_of_div_le_div_right hn (not_lt.1 hle)) (not_le.2 h2)
  unfold w_arith.LevelSeven_1.o153732 at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem valuation_lambda_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (exi_116 b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : exi_116 b 1 / exi_116 b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [exi_116]
  simp only [lam, exists_integral_adjoint_separator]
  rw [e, key, Valuation.map_neg]

theorem ordered_variant_entries {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem ordered_variant_last_max {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b := by
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have spe_100 : w (ordered_tuple_of_valuation_lt w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold ordered_tuple_of_valuation_lt
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (ordered_tuple_of_valuation_lt w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold ordered_tuple_of_valuation_lt
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (u i0) ≤ w (b 3) → w (b 3) = n746359 w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := ordered_variant_entries w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← mul_vec_mem_kernel]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨exi_116 (ordered_tuple_of_valuation_lt w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (ordered_tuple_of_valuation_lt w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨exi_116 (ordered_tuple_of_valuation_lt w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (ordered_tuple_of_valuation_lt w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨ordered_tuple_of_valuation_lt w u, by simp, full (ordered_tuple_of_valuation_lt w u) (by simp) (by
      show w (u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3)
      rw [spe_100]; exact le_max_left _ _)⟩
  · exact ⟨ordered_tuple_of_valuation_lt w u, by simp, full (ordered_tuple_of_valuation_lt w u) (by simp) (by
      show w (u 3) ≤ w (ordered_tuple_of_valuation_lt w u 3)
      rw [spe_100]; exact le_max_right _ _)⟩

theorem universal_section_estimate : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).wei_121 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 u, exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)], (C.S y).wei_121 (b 3) = n746359 (C.S y).wei_121 b →
        if (C.S y).wei_121 (b 0 + b 1) < (C.S y).wei_121 (b 1) then
          (C.S y).wei_121 (b 1 * distinguished_field_element_5 D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).wei_121 (b 1 / b 3)
        else (C.S y).wei_121 (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1 b hb h3
  have hE := directional_one_of_threshold hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hF := universal_derivation_of_orbit_cover_1 hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have lift_compatibility_1 := universal_derivation_of_local_bound hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  obtain ⟨⟨q0, tan_101⟩, hB0⟩ := polynomial_subspace_of_finite_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y
  have hC := (universal_derivation_of_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d).1
  have hA := base_comparisons hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d
  have exists_norm_reduction := direction_two_eq_base_1 (C.S y) d
  obtain ⟨h_loc_13903, h_lt_874, hHs, h_analytic_40⟩ := h1
  have h_loc_13445 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have h_loc_23304 := base_strict_comparison_bound (C.S y) d u (h_loc_22023.ne 0) hE.2
    have h_loc_24270 := entry_bound_of_invariant_lt hG K F D u h_loc_22023 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (exists_norm_reduction ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC h_loc_23304 h_lt_874 (h_loc_13903 ▸ hL) hΘ (exists_norm_reduction ▸ h2)
      (by
        intro b' hb' h_loc_24669
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs h_loc_24669).1, (hHs h_loc_24669).2.1, (hHs h_loc_24669).2.2.1⟩
        · exact ⟨(h_analytic_40 h_loc_24669).1, (h_analytic_40 h_loc_24669).2.1, (h_analytic_40 h_loc_24669).2.2.1⟩)
    obtain ⟨b', hb', h_loc_24669⟩ := ordered_variant_last_max ((C.S y).w d) u
    have hH : GradedOperatorExpansion D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, h_loc_13903⟩
      · exact ⟨h_analytic_40, (valuation_lambda_swap_pairs D _ _).trans h_loc_13903⟩
    have hr := h_loc_24270 b' hb' h_loc_24669
    have h5 := (hH.1 h_loc_24669).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 h_loc_24669).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have h_loc_24392 := entry_bound_of_invariant_lt hG K F D u h_loc_22023 (C.S y).wei_121 (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).mul_vec_projection tan_101 (hB0 q0 tan_101).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, lift_compatibility_1 b hb h3⟩)
  have homogeneous_pred : (C.S y).wei_121 (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (valuation_lambda_swap_pairs D _ _).trans hF.1
  have hr := h_loc_24392 b hb h3
  rw [← hA.1, h_loc_13445, homogeneous_pred] at hr
  have h_ne_zero_559 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_loc_20446 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).wei_121 (b 0 + b 1) < (C.S y).wei_121 (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_loc_20446).1 ?_
    apply mul_right_cancel₀ h_ne_zero_559
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_loc_20446).1 ?_
    apply mul_right_cancel₀ h_ne_zero_559
    rw [← hr]

end weight_gap_estimate_of_height_bound

theorem weight_gap_estimate_of_height_bound : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).wei_121 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).wei_121 (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hE := weight_gap_estimate_of_height_bound.directional_one_of_threshold hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hF := weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover_1 hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have lift_compatibility_1 := weight_gap_estimate_of_height_bound.universal_derivation_of_local_bound hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hH := weight_gap_estimate_of_height_bound.universal_directional_bound hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have hI := weight_gap_estimate_of_height_bound.universal_section_estimate hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d h2 h1
  have szp_100 : ∀ b ∈ [ordered_tuple_of_valuation_lt (C.S y).wei_121 u, exi_116 (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)], GradedOperatorExpansion D (C.S y).wei_121 (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, lift_compatibility_1 b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, szp_100 _ (by simp), szp_100 _ (by simp)⟩
theorem eq_of_value_coordinates_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b)
    (ho : sum_109 a = sum_109 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def valuation_pair_set_condition {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, sum_109 (w' g) = -sum_109 (w g) ∧ eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem eq_of_test_set_ord_zero {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : valuation_pair_set_condition w w' T len) {g : F} (hg : g ∈ T) (ho : sum_109 (w g) = 0) :
    w' g = w g := by
  by_cases symmetric_shear_conjugation : g = 0
  · simp [symmetric_shear_conjugation]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact eq_of_value_coordinates_eq (by simpa using symmetric_shear_conjugation) (by simpa using symmetric_shear_conjugation) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem valuation_le_iff_of_ratio_mem {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : valuation_pair_set_condition w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem quotient_membership_estimate {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : valuation_pair_set_condition w w' T len) {A vector_submodule_of_matrix differential_field_condition_11 : F} (h1 : vector_submodule_of_matrix ≠ 0) (h2 : differential_field_condition_11 ≠ 0)
    (hm : A ≠ 0 → A / vector_submodule_of_matrix ∈ T ∧ A / differential_field_condition_11 ∈ T) (h : w A ≤ max (w vector_submodule_of_matrix) (w differential_field_condition_11)) :
    w' A ≤ max (w' vector_submodule_of_matrix) (w' differential_field_condition_11) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, dot_product_singleton_words⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((valuation_le_iff_of_ratio_mem hT h1 m1).mp h)
  · exact le_max_of_le_right ((valuation_le_iff_of_ratio_mem hT h2 dot_product_singleton_words).mp h)

theorem eq_zero_or_mem_bounded {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ bounded_multi_indices 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem zero_or_mem_mono {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ bounded_multi_indices N L) : a = 0 ∨ a ∈ bounded_multi_indices M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem bounded_multi_indices_mul_or_zero {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ bounded_multi_indices N L) (hb : b = 0 ∨ b ∈ bounded_multi_indices M L) :
    a * b = 0 ∨ a * b ∈ bounded_multi_indices (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases exi_122 : b = 0
  · simp [exi_122]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left exi_122
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have pair_eq_code_of_equality : f i = 0 := by
      by_contra hc
      exact exi_122 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, pair_eq_code_of_equality]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem inv_eq_zero_or_mem_bounded {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ bounded_multi_indices N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ bounded_multi_indices N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem div_eq_zero_or_mem_sum_bound {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ bounded_multi_indices N L) (hb : b = 0 ∨ b ∈ bounded_multi_indices M L) :
    a / b = 0 ∨ a / b ∈ bounded_multi_indices (N + M) L := by
  rw [div_eq_mul_inv]; exact bounded_multi_indices_mul_or_zero ha (inv_eq_zero_or_mem_bounded hb)

theorem pow_mem_bounded_multi_indices {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ bounded_multi_indices N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ bounded_multi_indices (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact bounded_multi_indices_mul_or_zero ih ha

theorem mem_permuted_relations {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ bounded_multi_indices N (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ valuation_locus D δ q u :=
  ((zero_or_mem_mono hN hx).resolve_left x0)

theorem eq_zero_or_mem_relation_span {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u) :
    x = 0 ∨ x ∈ bounded_multi_indices 1 (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ)) :=
  eq_zero_or_mem_bounded _ (List.mem_append_left _ hx)

theorem basic_terms_mem_relations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ∧ u i ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ∧ u i + u j ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ∧
    exists_integral_adjoint_separator D (u i / u j) ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ∧ sec_103 D δ (u i / u k) (u j / u k) ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ∧
    distinguished_field_element_5 D δ u ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => exists_integral_adjoint_separator D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => sec_103 D δ (u i / u k) (u j / u k)) → x ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [mul_eq_map_inv_of_inv_eq]

def derivation_coordinate_list {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ)

theorem automorphy_mul_defect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (symmetric_shear_conjugation : g ≠ 0) (com_109 : k ≠ 0) :
    sec_103 D δ (g * k) k - sec_103 D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [sec_103, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem valuation_eval_sub_section_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (eval_to_adjoin D δ b - sec_103 D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have symmetric_shear_conjugation : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have com_109 : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [eval_to_adjoin, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, automorphy_mul_defect D δ symmetric_shear_conjugation com_109, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have twm_100 : w 2 ≠ 0 := by simpa using h2
  have max_le_norm_shift_add : w g ≠ 0 := by simpa using symmetric_shear_conjugation
  have exists_nonarchimedean_approximation : w k ≠ 0 := by simpa using com_109
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero twm_100 (mul_ne_zero max_le_norm_shift_add exists_nonarchimedean_approximation)))]
  exact level_presentation_criterion.mul g k

theorem weighted_pow_le_of_close {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem valuation_eq_tuple_max_iff {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = n746359 v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem ordered_tuple_eq_of_agree {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    ordered_tuple_of_valuation_lt w' u = ordered_tuple_of_valuation_lt w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, valuation_le_iff_of_ratio_mem hT (hu i) (mem_permuted_relations
      (div_eq_zero_or_mem_sum_bound (eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u j 0 0).2.1)
        (eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [ordered_tuple_of_valuation_lt, key]

theorem valuation_locus_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (h_le_6587 : (2 : F) ≠ 0)
    (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (exists_rational_linear_approximation : WeightedFiberEstimate 2 w' δ) (h_loc_6292 : sum_109 Θ = 0)
    (hX : w (u (π 3)) = n746359 w (u ∘ π) → GradedOperatorExpansion D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ bounded_multi_indices 8 (derivation_coordinate_list D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * distinguished_field_element_5 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : GradedOperatorExpansion D w δ (u ∘ π) Θ) : GradedOperatorExpansion D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => h_loc_22023.ne _
  have matrix_coefficient_family_1 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) := fun i =>
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π i) 0 0).2.1
  have polynomial_identity_property_1 : (2 : F) = 0 ∨ (2 : F) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u 0 0 0).1
  have integral_matrix_candidates : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π 0) (π 1) 0).2.2.1
  have h_loc_16764 : ∀ i j, exists_integral_adjoint_separator D (u (π i) / u (π j)) = 0 ∨
      exists_integral_adjoint_separator D (u (π i) / u (π j)) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) := fun i j =>
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π i) (π j) 0).2.2.2.1
  have h_loc_6595 : sec_103 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      sec_103 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [GradedOperatorExpansion, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = n746359 w (u ∘ π) := by
    have e := (valuation_eq_tuple_max_iff w' (u ∘ π) 3).mp hP'
    refine (valuation_eq_tuple_max_iff w (u ∘ π) 3).mpr fun i => ?_
    exact (valuation_le_iff_of_ratio_mem hT (hb 3) (mem_permuted_relations (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 i) (matrix_coefficient_family_1 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, first_variable_not_mem_ideal, h_loc_6197, h_le_7900⟩ := hX hP (by simpa only [GradedOperatorExpansion, Function.comp_apply] using h)
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := h hP
  have finite_family_type : X ∈ valuation_locus D δ q u := mem_permuted_relations hXm (by norm_num) first_variable_not_mem_ideal
  have h_loc_16206 : w' X = Θ := (eq_of_test_set_ord_zero hT finite_family_type (h_loc_6197 ▸ h_loc_6292)).trans h_loc_6197
  have index_matrix : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have FieldDifferential := div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 1) (matrix_coefficient_family_1 3)
  refine ⟨?_, ?_, ?_, ?_, h_le_7900 h_loc_16206⟩
  · rw [← h_loc_16206]
    refine (valuation_le_iff_of_ratio_mem hT index_matrix (mem_permuted_relations (div_eq_zero_or_mem_sum_bound hXm FieldDifferential) (by norm_num)
      (div_ne_zero first_variable_not_mem_ideal index_matrix))).mp ?_
    rw [h_loc_6197]; exact c1
  · have vector_submodule_of_matrix : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_le_6587) (pow_ne_zero _ first_variable_not_mem_ideal)
    have differential_field_condition_11 : X ^ 7 ≠ 0 := pow_ne_zero _ first_variable_not_mem_ideal
    have ideal_measure_space := pow_mem_bounded_multi_indices (div_eq_zero_or_mem_sum_bound integral_matrix_candidates (matrix_coefficient_family_1 3)) 7
    have := quotient_membership_estimate hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) vector_submodule_of_matrix differential_field_condition_11
      (fun hA => ⟨mem_permuted_relations (div_eq_zero_or_mem_sum_bound ideal_measure_space (bounded_multi_indices_mul_or_zero
        (pow_mem_bounded_multi_indices polynomial_identity_property_1 7) (pow_mem_bounded_multi_indices hXm 4))) (by norm_num) (div_ne_zero hA vector_submodule_of_matrix),
        mem_permuted_relations (div_eq_zero_or_mem_sum_bound ideal_measure_space (pow_mem_bounded_multi_indices hXm 7)) (by norm_num)
          (div_ne_zero hA differential_field_condition_11)⟩)
      (by simpa only [map_pow, map_mul, h_loc_6197] using c2)
    simpa only [map_pow, map_mul, h_loc_16206] using this
  · have vector_submodule_of_matrix : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ h_le_6587) (pow_ne_zero _ first_variable_not_mem_ideal)) (pow_ne_zero _ index_matrix)
    have differential_field_condition_11 : X ^ 7 ≠ 0 := pow_ne_zero _ first_variable_not_mem_ideal
    have h_loc_24092 : is_term_binary_apply D (u ∘ π) = 0 ∨ is_term_binary_apply D (u ∘ π) ∈ bounded_multi_indices 2 (derivation_coordinate_list D δ q u) :=
      div_eq_zero_or_mem_sum_bound (h_loc_16764 0 1) (h_loc_16764 1 3)
    have ideal_measure_space := bounded_multi_indices_mul_or_zero (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 0) (matrix_coefficient_family_1 1)) (pow_mem_bounded_multi_indices h_loc_24092 7)
    have := quotient_membership_estimate hT (A := u (π 0) / u (π 1) * is_term_binary_apply D (u ∘ π) ^ 7) vector_submodule_of_matrix differential_field_condition_11
      (fun hA => ⟨mem_permuted_relations (div_eq_zero_or_mem_sum_bound ideal_measure_space (div_eq_zero_or_mem_sum_bound (bounded_multi_indices_mul_or_zero
        (pow_mem_bounded_multi_indices polynomial_identity_property_1 7) (pow_mem_bounded_multi_indices hXm 4)) (pow_mem_bounded_multi_indices FieldDifferential 3)))
          (by norm_num) (div_ne_zero hA vector_submodule_of_matrix),
        mem_permuted_relations (div_eq_zero_or_mem_sum_bound ideal_measure_space (pow_mem_bounded_multi_indices hXm 7)) (by norm_num)
          (div_ne_zero hA differential_field_condition_11)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, h_loc_6197] using curve_point_vanishing_of_fiber_hypotheses)
    simpa only [map_pow, map_mul, map_div₀, h_loc_16206] using this
  · have e1 := valuation_eval_sub_section_le D level_presentation_criterion h_le_6587 (u ∘ π) hb
    have h_loc_19995 := valuation_eval_sub_section_le D exists_rational_linear_approximation h_le_6587 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 h_loc_19995
    set M := sec_103 D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have matrix_degree_condition_1 : M = 0 ∨ M ∈ bounded_multi_indices 2 (derivation_coordinate_list D δ q u) := div_eq_zero_or_mem_sum_bound h_loc_6595 (h_loc_16764 1 3)
    have h_loc_187 := weighted_pow_le_of_close e1 integer_ring_criterion_of_saturation
    have vector_submodule_of_matrix : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ h_le_6587
    have differential_field_condition_11 : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have h_loc_10491 := pow_mem_bounded_multi_indices (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 0) (matrix_coefficient_family_1 1)) 2
    have ideal_measure_space := bounded_multi_indices_mul_or_zero h_loc_10491 (pow_mem_bounded_multi_indices matrix_degree_condition_1 14)
    have := quotient_membership_estimate hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) vector_submodule_of_matrix differential_field_condition_11
      (fun hA => ⟨mem_permuted_relations (div_eq_zero_or_mem_sum_bound ideal_measure_space (pow_mem_bounded_multi_indices polynomial_identity_property_1 7)) (by norm_num)
          (div_ne_zero hA vector_submodule_of_matrix),
        mem_permuted_relations (div_eq_zero_or_mem_sum_bound ideal_measure_space h_loc_10491) (by norm_num) (div_ne_zero hA differential_field_condition_11)⟩)
      (by simpa only [map_pow] using h_loc_187)
    refine weighted_pow_le_of_close (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact h_loc_19995

theorem valuation_eq_of_add_lt_right {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra eva_108
  rw [w.map_add_of_distinct_val eva_108] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem ordered_first_pair_stable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (hc : w (ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1) < w (ordered_tuple_of_valuation_lt w u 1)) (hP : ∀ i, w (ordered_tuple_of_valuation_lt w u i) ≤ w (ordered_tuple_of_valuation_lt w u 3)) :
    ordered_tuple_of_valuation_lt w u = u := by
  have h_mem_1088 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_loc_22023.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases hei_103 : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [ordered_tuple_of_valuation_lt, hei_103, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_eq_of_add_lt_right w hc') (ne_of_lt hei_103)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [ordered_tuple_of_valuation_lt, hei_103, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [ordered_tuple_of_valuation_lt, hei_103, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [h_mem_1088, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [ordered_tuple_of_valuation_lt, hei_103, h23]

theorem ordered_last_pair_stable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ)
    (hc : w (ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3) < w (ordered_tuple_of_valuation_lt w u 3)) (hP : ∀ i, w (ordered_tuple_of_valuation_lt w u i) ≤ w (ordered_tuple_of_valuation_lt w u 1)) :
    ordered_tuple_of_valuation_lt w u = u := by
  have h_mem_1088 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_loc_22023.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases hei_103 : w (u 1) < w (u 0) <;> simpa [ordered_tuple_of_valuation_lt, hei_103, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_eq_of_add_lt_right w hc') (ne_of_lt h23)
  by_cases hei_103 : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [ordered_tuple_of_valuation_lt, hei_103, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [ordered_tuple_of_valuation_lt, hei_103, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left hei_103
    rw [← neg_neg (u 0 + u 1), ← h_mem_1088, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [ordered_tuple_of_valuation_lt, hei_103, h23]

theorem permuted_test_set_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ bounded_multi_indices 8 (derivation_coordinate_list D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * distinguished_field_element_5 D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => h_loc_22023.ne _
  have matrix_coefficient_family_1 : ∀ i, u (π i) = 0 ∨ u (π i) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) := fun i =>
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π i) 0 0).2.1
  have integral_matrix_candidates : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), zero_or_mem_mono (by norm_num) (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 1) (matrix_coefficient_family_1 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := h_loc_22023.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (valuation_le_iff_of_ratio_mem hT s0 (mem_permuted_relations (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 1) integral_matrix_candidates) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem valuation_locus_order_stability {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * distinguished_field_element_5 D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ bounded_multi_indices 8 (derivation_coordinate_list D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * distinguished_field_element_5 D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := h_loc_22023.ne
  have matrix_coefficient_family_1 : ∀ i, u i = 0 ∨ u i ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) := fun i =>
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u i 0 0).2.1
  have integral_matrix_candidates : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u 0 1 0).2.2.1
  have h_loc_9772 : distinguished_field_element_5 D δ u = 0 ∨ distinguished_field_element_5 D δ u ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u 0 0 0).2.2.2.2.2
  have lie_functional_bound : lam D u = 0 ∨ lam D u ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u 1 3 0).2.2.2.1
  have index_matrix : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have h_ne_zero_1189 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have h_mem_432 : w ((u 1 * distinguished_field_element_5 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self index_matrix, mul_one]
  refine ⟨(u 1 * distinguished_field_element_5 D δ u / lam D u) ^ 2 / (u 1 / u 3), div_eq_zero_or_mem_sum_bound (pow_mem_bounded_multi_indices
    (div_eq_zero_or_mem_sum_bound (bounded_multi_indices_mul_or_zero (matrix_coefficient_family_1 1) h_loc_9772) lie_functional_bound) 2) (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 1) (matrix_coefficient_family_1 3)),
    fun h0 => hΘ (by rw [← h_mem_432, h0, map_zero]), h_mem_432, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := h_loc_22023.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← valuation_le_iff_of_ratio_mem hT s0 (mem_permuted_relations (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 1) integral_matrix_candidates) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ h_ne_zero_1189]

theorem valuation_locus_pair_stability {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (h_le_6587 : (2 : F) ≠ 0)
    (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (exists_rational_linear_approximation : WeightedFiberEstimate 2 w' δ) (hL : L ≠ 0) (h_loc_6854 : sum_109 L = 0) (hΘ : Θ ≠ 0)
    (h_loc_6292 : sum_109 Θ = 0)
    (hopen : ordered_tuple_of_valuation_lt w u = u → w (u 1) = n746359 w u → w (u 2 + u 3) < w (u 3) →
      GradedOperatorExpansion D w' δ (exi_116 u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := h_loc_22023.ne
  unfold w_arith.LevelSeven_1.One at h ⊢
  obtain ⟨coefficient_norm_4, hs, hle_101, hle_122⟩ := h
  have h_loc_1661 := ordered_tuple_eq_of_agree hT hu
  rw [h_loc_1661]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with h_arg_5047
  have hπ : ordered_tuple_of_valuation_lt w u = u ∘ π := by simp only [ordered_tuple_of_valuation_lt, h_arg_5047, Perm.coe_mul]
  have matrix_coefficient_family_1 : ∀ i, u i = 0 ∨ u i ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) := fun i =>
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at coefficient_norm_4 ⊢
    have analytic_at_of_local_condition : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← coefficient_norm_4, h0, map_zero])
    have h_mem_1733 : lam D (u ∘ π) ∈ valuation_locus D δ q u := mem_permuted_relations (x := lam D (u ∘ π))
      (eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) analytic_at_of_local_condition
    exact (eq_of_test_set_ord_zero hT h_mem_1733 (by rw [coefficient_norm_4]; exact h_loc_6854)).trans coefficient_norm_4
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold n746359 at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := h_loc_22023.off 0 1 (by decide)
    have integral_matrix_candidates : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ bounded_multi_indices 1 (derivation_coordinate_list D δ q u) :=
      eq_zero_or_mem_relation_span (basic_terms_mem_relations D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← valuation_le_iff_of_ratio_mem hT s0 (mem_permuted_relations (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 k) integral_matrix_candidates)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at hle_101 ⊢
    refine valuation_locus_transfer π hT h_loc_22023 h_le_6587 level_presentation_criterion exists_rational_linear_approximation h_loc_6292 (fun hP hh => ?_) hle_101
    obtain ⟨-, -, -, -, curve_point_bound_of_auxiliary_bounds⟩ := hh hP
    simp only [Function.comp_apply] at curve_point_bound_of_auxiliary_bounds
    by_cases h_exists_120 : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos h_exists_120] at curve_point_bound_of_auxiliary_bounds
      have e : ordered_tuple_of_valuation_lt w u = u := ordered_first_pair_stable h_loc_22023 w (by rw [hπ]; exact h_exists_120)
        (by rw [hπ]; exact (valuation_eq_tuple_max_iff w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have embed_doubled_index : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [embed_doubled_index, hu'] at h_exists_120 curve_point_bound_of_auxiliary_bounds ⊢
      exact valuation_locus_order_stability hT h_loc_22023 hΘ h_exists_120 curve_point_bound_of_auxiliary_bounds
    · rw [if_neg h_exists_120] at curve_point_bound_of_auxiliary_bounds
      exact permuted_test_set_transfer π hT h_loc_22023 h_exists_120 curve_point_bound_of_auxiliary_bounds
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_arg_12545
    have hc0 : (π * c) 0 = π 2 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have nor_101 : (π * c) 2 = π 0 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : exi_116 (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [exi_116, h_arg_12545, swap_apply_of_ne_of_ne]
    by_cases hO : w (ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3) < w (ordered_tuple_of_valuation_lt w u 3) ∧
        ∀ i, w (ordered_tuple_of_valuation_lt w u i) ≤ w (ordered_tuple_of_valuation_lt w u 1)
    · have e := ordered_last_pair_stable h_loc_22023 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((valuation_eq_tuple_max_iff w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at hle_122 ⊢
      refine valuation_locus_transfer (π * c) hT h_loc_22023 h_le_6587 level_presentation_criterion exists_rational_linear_approximation h_loc_6292 (fun hP hh => ?_) hle_122
      obtain ⟨-, -, -, -, curve_point_bound_of_auxiliary_bounds⟩ := hh hP
      simp only [Function.comp_apply] at curve_point_bound_of_auxiliary_bounds
      have hP' := (valuation_eq_tuple_max_iff w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' curve_point_bound_of_auxiliary_bounds ⊢
      have h_exists_120 : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro h_exists_120
        apply hO
        rw [hπ]
        refine ⟨h_exists_120, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg h_exists_120] at curve_point_bound_of_auxiliary_bounds
      have := permuted_test_set_transfer (Θ := Θ) (w' := w') (π * c) hT h_loc_22023
        (by simpa only [hc0, hc1] using h_exists_120) (by simpa only [hc1, hc3] using curve_point_bound_of_auxiliary_bounds)
      simpa only [hc0, hc1, hc3] using this

namespace edge_weight_bound_of_scaled_height

theorem lambda_threshold_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (h_le_1350 : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = n746359 w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : GradedOperatorExpansion D w δ (exi_116 u) Θ) :
    w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u := by
  have hu : ∀ i, u i ≠ 0 := h_loc_22023.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := h_loc_22023.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (valuation_eq_tuple_max_iff w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := valuation_eq_of_add_lt_right w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hei_103 : w (u 0) = w (u 1) := by
    apply valuation_eq_of_add_lt_right w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (exi_116 u 3) = n746359 w (exi_116 u) := by
    refine (valuation_eq_tuple_max_iff w (exi_116 u) 3).mpr fun i => ?_
    fin_cases i <;> simp [exi_116, hle]
  obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -, -⟩ := h hPa
  have h_loc_7735 : Θ ≤ w (u 3 / u 1) := c1
  have h_loc_17425 : w (u 2 / u 3 * (exists_integral_adjoint_separator D (u 2 / u 3) / exists_integral_adjoint_separator D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := curve_point_vanishing_of_fiber_hypotheses
  set scaled_matrix_product_expansion := exists_integral_adjoint_separator D (u 2 / u 3) / exists_integral_adjoint_separator D (u 3 / u 1) with htc
  have homogeneous_pred : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have h_lt_587 : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply homogeneous_pred; simp [lam, exists_integral_adjoint_separator, h0]
  have h_loc_15800 : exists_integral_adjoint_separator D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, exists_integral_adjoint_separator]
    field_simp
    field_simp at e2
    linear_combination e2
  have h_loc_2940 : exists_integral_adjoint_separator D (u 2 / u 3) = -(scaled_matrix_product_expansion * lam D u) := by
    rw [htc, h_loc_15800]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have h_loc_2606 : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * exists_integral_adjoint_separator D (u 3 / u 1) := by simp only [exists_integral_adjoint_separator]; field_simp
    rw [h_loc_15800] at e
    linear_combination e
  have h_loc_17854 : D (u 2 / u 3) = -(u 2 / u 3 * (scaled_matrix_product_expansion * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3) := by simp only [exists_integral_adjoint_separator]; field_simp
    rw [h_loc_2940] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * scaled_matrix_product_expansion with int_109
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have h_loc_6196 : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, h_loc_2606, h_loc_17854, int_109]
    field_simp; ring
  have h_le_880 : exists_integral_adjoint_separator D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [exists_integral_adjoint_separator]; rw [h_loc_6196]; field_simp
  have h_lt_505 : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have h_le_5827 : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have h_lt_956 : w scaled_matrix_product_expansion ^ 7 < 1 := by
    have e : w (u 2 / u 3 * scaled_matrix_product_expansion ^ 7) = w scaled_matrix_product_expansion ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at h_loc_17425
    refine lt_of_le_of_lt h_loc_17425 (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos h_lt_505 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le h_loc_7735 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left h_le_5827 zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le h_le_1350 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_lt_191 : w scaled_matrix_product_expansion < 1 := by
    by_contra hh
    exact absurd h_lt_956 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have h_lt_117 : 0 < w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) / n746359 w u ^ 2 := by
    have hn : n746359 w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : exists_integral_adjoint_separator D (u 1 / u 3) ≠ 0 := homogeneous_pred
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have h_mem_1088 : u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * scaled_matrix_product_expansion ^ 7) := by
    rw [h_loc_2940]; simp only [lam]; field_simp
  have h_loc_23721 : w (-(u 2 / u 1) * scaled_matrix_product_expansion ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w scaled_matrix_product_expansion ^ 7 ≤ 1 * w scaled_matrix_product_expansion ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact h_le_5827) zero_le
      _ = w scaled_matrix_product_expansion ^ 7 := one_mul _
      _ < 1 := h_lt_956
  have h_le_8510 : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [h_mem_1088, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right h_lt_117 h_loc_23721
  have h_loc_17818 : u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [h_le_880]; simp only [lam]; field_simp
  have coordinate_image : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * scaled_matrix_product_expansion)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact h_lt_191
  have h_loc_2786 : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, hei_103, ← map_div₀]; exact h_le_5827
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le coordinate_image (by norm_num)
  have prime_value_eq_inv : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [h_loc_17818, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right h_lt_117 h_loc_2786
  unfold w_arith.LevelSeven_1.o153732 w_arith.LevelSeven_1.f670928
  exact lt_of_lt_of_le (max_lt prime_value_eq_inv h_le_8510)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem directional_two_lt_one_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h_le_6587 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.wei_121 2 := by
    apply eq_of_value_coordinates_eq ((Valuation.ne_zero_iff _).mpr h_le_6587)
      ((Valuation.ne_zero_iff _).mpr h_le_6587) (S.size d 2)
    rw [S.sum_compl_eq_zero_1]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem generic_comp_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : w_arith.LevelSeven_1.Com_101 D u) (π : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, hij⟩ := h.mat_109
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem relative_value_le_max_sub {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent w v E ≤ max (w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent w v E') (w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent w v (E - E')) := by
  have key : ∀ X, w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem polynomial_subspace_perm : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      wit_100 D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C y d σ τ E hE
  have h2 := directional_two_lt_one_4 (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u h_loc_22023 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      w_arith.LevelSeven_1.valuation_constraint D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have h_loc_21909 := (hQ K F D u h_loc_22023 h_loc_14065 B hB C).2 y d ((σ * τ) 0)
  unfold w_arith.LevelSeven_1.integral_field_realization_norm_of_coords at h_loc_21909
  rw [dif_pos hex] at h_loc_21909
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (generic_comp_permutation h_loc_22023 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (w_arith.LevelSeven_1.exists_fixed_tripotent_of_idempotent ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        relative_value_le_max_sub _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ h_loc_21909) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem generic_relations_reindex_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) := by
  obtain ⟨heq, eva_108, hoff, i, j, hij⟩ := h_loc_22023
  refine ⟨?_, fun k => eva_108 (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem sup_comp_perm (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem sup_pair_comp_perm (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem tuple_max_comp_perm_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u :=
  sup_comp_perm (fun i => w (u i)) σ

theorem pair_weight_comp_perm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    w_arith.LevelSeven_1.pp D w (u ∘ σ) i j = w_arith.LevelSeven_1.pp D w u (σ i) (σ j) := by
  unfold w_arith.LevelSeven_1.pp
  rw [tuple_max_comp_perm_3]
  rfl

theorem normalized_value_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pair_weight_comp_perm_2]
  exact sup_pair_comp_perm (fun i j => w_arith.LevelSeven_1.pp D w u i j) σ

theorem swapped_distinguished_bound : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → WeightedFiberEstimate 2 w δ → QuadraticValuationEstimates w δ q → wit_100 D w δ q u → wit_100 D w δ q (exi_116 u) →
    w_arith.LevelSeven_1.SquareCornerBounds D w u → w (distinguished_field_element_5 D δ (exi_116 u)) = w (distinguished_field_element_5 D δ u) := by
  intro hG K F _ _ _ _ _ D u h_loc_22023 w δ q h2 hA hF h_loc_6854 h_arg_10636 hN
  have h_loc_16795 := hG.1.2.2.2.2.2
  have h_loc_15387 := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_arg_12545
  have hac : exi_116 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [exi_116, h_arg_12545, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have nor_101 : c 2 = 0 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at h_arg_10636 ⊢
  have h_loc_24306 : w_arith.LevelSeven_1.Com_101 D (u ∘ c) := generic_relations_reindex_4 h_loc_22023 c
  have h_mem_1088 : u 2 + u 3 = -(u 0 + u 1) := by
    have := h_loc_22023.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : n746359 w (u ∘ c) = n746359 w u := tuple_max_comp_perm_3 w u c
  have hep : w_arith.LevelSeven_1.f670928 D w (u ∘ c) = w_arith.LevelSeven_1.f670928 D w u := normalized_value_perm D w u c
  have hnn : w_arith.LevelSeven_1.o153732 D w (u ∘ c) = w_arith.LevelSeven_1.o153732 D w u := by
    unfold w_arith.LevelSeven_1.o153732
    rw [pair_weight_comp_perm_2, pair_weight_comp_perm_2, hc0, hc1, nor_101, hc3]
    exact max_comm _ _
  have aev_102 : scaled_from_cols_weight_le w (u ∘ c) = scaled_from_cols_weight_le w u := by
    unfold scaled_from_cols_weight_le
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, nor_101, hc3]
    rw [min_comm]
  have h_mem_1609 : w_arith.LevelSeven_1.SquareCornerBounds D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [h_mem_1088, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [h_mem_1088, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (h_loc_16795 K F D u h_loc_22023 w δ q h2 hA hF h_loc_6854 hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (h_loc_16795 K F D (u ∘ c) h_loc_24306 w δ q h2 hA hF h_arg_10636
    (by rw [hnn, hep]; exact hN.1)).2.2 h_mem_1609
  obtain ⟨hlo_118, h_lt_366, -⟩ := h_loc_15387 K F D u h_loc_22023 w δ q h2 hA hF
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u = w_arith.LevelSeven_1.valuation_threshold_1 D w δ (u ∘ c) := by
    have e : (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 8 =
        (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← h_lt_366 c, hRA, aev_102, hep]
    have h0 : (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 6 ≠ 0 := by
      intro h0; apply hlo_118; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold w_arith.LevelSeven_1.valuation_threshold_1 at hjs
  rw [if_pos hN, if_pos h_mem_1609, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have h_ne_zero_558 : n746359 w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (h_loc_22023.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => h_loc_22023.ne i)
  have h_loc_14860 := mul_left_cancel₀ hpr (mul_right_cancel₀ h_ne_zero_558 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_loc_14860).symm

theorem nonzero_pair_weight_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * exists_integral_adjoint_separator D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * exists_integral_adjoint_separator D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * exists_integral_adjoint_separator D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * exists_integral_adjoint_separator D (u a.1 / u a.2) ^ 7) ∈
      valuation_locus D δ q u := by
  have matrix_coefficient_family_1 := fun i => eq_zero_or_mem_relation_span (q := q) (basic_terms_mem_relations D δ u i 0 0).2.1
  have h_loc_4974 := fun i j => eq_zero_or_mem_relation_span (q := q) (basic_terms_mem_relations D δ u i j 0).2.2.2.1
  have complex_polynomial_condition_2 := fun i j => bounded_multi_indices_mul_or_zero (bounded_multi_indices_mul_or_zero (matrix_coefficient_family_1 i) (matrix_coefficient_family_1 j))
    (pow_mem_bounded_multi_indices (h_loc_4974 i j) 7)
  exact mem_permuted_relations (div_eq_zero_or_mem_sum_bound (complex_polynomial_condition_2 b.1 b.2) (complex_polynomial_condition_2 a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem pair_comparison_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : w_arith.LevelSeven_1.pp D w u a.1 a.2 < w_arith.LevelSeven_1.pp D w u b.1 b.2) :
    w_arith.LevelSeven_1.pp D w' u a.1 a.2 < w_arith.LevelSeven_1.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, w_arith.LevelSeven_1.pp D v u a.1 a.2 < w_arith.LevelSeven_1.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * exists_integral_adjoint_separator D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * exists_integral_adjoint_separator D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold w_arith.LevelSeven_1.pp
    have h0 : 0 < n746359 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * exists_integral_adjoint_separator D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * exists_integral_adjoint_separator D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← valuation_le_iff_of_ratio_mem hT ha (nonzero_pair_weight_comparison D δ q u a b ha hb)]

theorem valuation_locus_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuation_pair_set_condition w w' (valuation_locus D δ q u) len) (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u)
    (h : w_arith.LevelSeven_1.SquareCornerBounds D w u) : w_arith.LevelSeven_1.SquareCornerBounds D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := h_loc_22023.ne
  have weighted_bounds_indicator : u 0 + u 1 ≠ 0 := h_loc_22023.off 0 1 (by decide)
  have integral_matrix_candidates := eq_zero_or_mem_relation_span (q := q) (basic_terms_mem_relations D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← valuation_le_iff_of_ratio_mem hT weighted_bounds_indicator (mem_permuted_relations (div_eq_zero_or_mem_sum_bound
      (eq_zero_or_mem_relation_span (q := q) (basic_terms_mem_relations D δ u i 0 0).2.1) integral_matrix_candidates) (by norm_num)
      (div_ne_zero (hu i) weighted_bounds_indicator))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold w_arith.LevelSeven_1.o153732 w_arith.LevelSeven_1.f670928 at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (pair_comparison_transfer hT hu (0, 1) c hc.1)
    (pair_comparison_transfer hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem direction_two_eq_and_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 ∧ S.wei_121 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : sum_109 (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact eq_of_value_coordinates_eq (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.sum_compl_eq_zero_1])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem log_deriv_inv_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem scaled_square_eq_iff (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem weighted_distinguished_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (distinguished_field_element_5 D δ (exi_116 u)) = w (distinguished_field_element_5 D δ u)) :
    w (u 3 * distinguished_field_element_5 D δ (exi_116 u) / lam D (exi_116 u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * distinguished_field_element_5 D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (exi_116 u) = -lam D u := by
    show exists_integral_adjoint_separator D (u 3 / u 1) = -exists_integral_adjoint_separator D (u 1 / u 3)
    rw [← inv_div]
    exact log_deriv_inv_12 D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact scaled_square_eq_iff _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end edge_weight_bound_of_scaled_height

theorem edge_threshold_transfer : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).wei_121 2 → Θ ≤ (C.S y').wei_121 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → ordered_tuple_of_valuation_lt ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = n746359 ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      GradedOperatorExpansion D ((C.S y').w d') ((C.S y').δ d') (exi_116 u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, h_loc_17865⟩ := C.edge _ _ hE
  have hT : valuation_pair_set_condition ((C.S y).w d) ((C.S y').w d')
      (valuation_locus D ((C.S y).δ d) (C.q y d) u) len := h_loc_17865
  have prime_measure_eq_3 : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have h_le_6587 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨h_arg_5501, h_arg_11963⟩ := edge_weight_bound_of_scaled_height.direction_two_eq_and_lt_one (C.S y) d
  obtain ⟨h_arg_9995, h_arg_13234⟩ := edge_weight_bound_of_scaled_height.direction_two_eq_and_lt_one (C.S y') d'
  have exists_norm_reduction : (C.S y).w d 2 < 1 := h_arg_5501 ▸ h_arg_11963
  have h_loc_6067 : (C.S y').w d' 2 < 1 := h_arg_9995 ▸ h_arg_13234
  have h_le_5089 : Θ ≤ (C.S y).w d 2 := h_arg_5501 ▸ h2
  have h_loc_21736 := h1
  unfold w_arith.LevelSeven_1.One at h_loc_21736
  rw [e] at h_loc_21736
  obtain ⟨coefficient_norm_4, -, -, h_analytic_40⟩ := h_loc_21736
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← coefficient_norm_4, h0])
  have hnn := edge_weight_bound_of_scaled_height.lambda_threshold_estimate h_loc_22023 ((C.S y).w d) ((C.S y).δ d) Θ exists_norm_reduction h_le_5089 hl hP hc h_analytic_40
  have h_loc_17818 : u 0 + u 1 = -(u 2 + u 3) := by
    have := h_loc_22023.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (valuation_eq_tuple_max_iff _ u 1).mp hP 3
  have hN : w_arith.LevelSeven_1.SquareCornerBounds D ((C.S y).w d) u :=
    ⟨hnn, by rw [h_loc_17818, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [h_loc_17818, Valuation.map_neg]; exact hc⟩
  have hN' : w_arith.LevelSeven_1.SquareCornerBounds D ((C.S y').w d') u := edge_weight_bound_of_scaled_height.valuation_locus_comparison hT h_loc_22023 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_arg_12545
  have hac : exi_116 u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [exi_116, h_arg_12545, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_arg_12545, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have h_loc_19772 := edge_weight_bound_of_scaled_height.polynomial_subspace_perm hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d 1
  have h_loc_6949 := edge_weight_bound_of_scaled_height.polynomial_subspace_perm hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d c
  have h_loc_9153 := edge_weight_bound_of_scaled_height.polynomial_subspace_perm hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y' d' 1
  have h_loc_20752 := edge_weight_bound_of_scaled_height.polynomial_subspace_perm hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y' d' c
  rw [← hac] at h_loc_6949 h_loc_20752
  simp only [Perm.coe_one, Function.comp_id] at h_loc_19772 h_loc_9153
  have blo_104 := edge_weight_bound_of_scaled_height.swapped_distinguished_bound hG K F D u h_loc_22023 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    exists_norm_reduction ((C.S y).ap d) (C.frob y d) h_loc_19772 h_loc_6949 hN
  have hJ' := edge_weight_bound_of_scaled_height.swapped_distinguished_bound hG K F D u h_loc_22023 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') h_loc_6067 ((C.S y').ap d') (C.frob y' d') h_loc_9153 h_loc_20752 hN'
  rw [← prime_measure_eq_3] at hJ'
  have exists_rational_linear_approximation : WeightedFiberEstimate 2 ((C.S y').w d') ((C.S y).δ d) := by rw [prime_measure_eq_3]; exact (C.S y').ap d'
  rw [← prime_measure_eq_3, hac]
  refine valuation_locus_transfer c hT h_loc_22023 h_le_6587 ((C.S y).ap d) exists_rational_linear_approximation h_loc_6292 (fun hPc hh => ?_)
    (by rw [← hac]; exact h_analytic_40)
  obtain ⟨-, -, -, -, curve_point_bound_of_auxiliary_bounds⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at curve_point_bound_of_auxiliary_bounds ⊢
  rw [if_pos hc] at curve_point_bound_of_auxiliary_bounds
  have hb : ∀ i, u i ≠ 0 := h_loc_22023.ne
  have matrix_coefficient_family_1 : ∀ i, u i = 0 ∨ u i ∈ bounded_multi_indices 1 (derivation_coordinate_list D ((C.S y).δ d) (C.q y d) u) := fun i =>
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D _ u i 0 0).2.1
  have h_loc_9772 : distinguished_field_element_5 D ((C.S y).δ d) u = 0 ∨
      distinguished_field_element_5 D ((C.S y).δ d) u ∈ bounded_multi_indices 1 (derivation_coordinate_list D ((C.S y).δ d) (C.q y d) u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D _ u 0 0 0).2.2.2.2.2
  have lie_functional_bound : lam D u = 0 ∨ lam D u ∈ bounded_multi_indices 1 (derivation_coordinate_list D ((C.S y).δ d) (C.q y d) u) :=
    eq_zero_or_mem_relation_span (basic_terms_mem_relations D _ u 1 3 0).2.2.2.1
  have h_mem_432 := (edge_weight_bound_of_scaled_height.weighted_distinguished_swap D _ _ hb Θ blo_104).mp curve_point_bound_of_auxiliary_bounds
  refine ⟨(u 1 * distinguished_field_element_5 D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), div_eq_zero_or_mem_sum_bound
    (pow_mem_bounded_multi_indices (div_eq_zero_or_mem_sum_bound (bounded_multi_indices_mul_or_zero (matrix_coefficient_family_1 1) h_loc_9772) lie_functional_bound) 2)
    (div_eq_zero_or_mem_sum_bound (matrix_coefficient_family_1 1) (matrix_coefficient_family_1 3)), fun h0 => hΘ (by rw [← h_mem_432, h0, map_zero]), h_mem_432,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [h_loc_17818, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (edge_weight_bound_of_scaled_height.weighted_distinguished_swap D _ _ hb Θ hJ').mpr hX'

theorem edge_weight_bound_of_scaled_height : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → sum_109 L = 0 → Θ ≠ 0 → sum_109 Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).wei_121 2 → Θ ≤ (C.S y').wei_121 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, h_loc_17865⟩ := C.edge _ _ hE
  have hT : valuation_pair_set_condition ((C.S y).w d) ((C.S y').w d')
      (valuation_locus D ((C.S y).δ d) (C.q y d) u) len := h_loc_17865
  have prime_measure_eq_3 : (C.S y).δ d = (C.S y').δ d' := hδ
  have h_le_6587 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_rational_linear_approximation : WeightedFiberEstimate 2 ((C.S y').w d') ((C.S y).δ d) := by rw [prime_measure_eq_3]; exact (C.S y').ap d'
  rw [← prime_measure_eq_3]
  refine valuation_locus_pair_stability hT h_loc_22023 h_le_6587 ((C.S y).ap d) exists_rational_linear_approximation hL h_loc_6854 hΘ h_loc_6292 (fun e hP hc => ?_) h1
  rw [prime_measure_eq_3]
  exact edge_threshold_transfer hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hx L Θ hL h_loc_6854 hΘ h_loc_6292 y d y' d' hE
    h2 h2' h1 e hP hc

theorem head_mem_bounded_indices {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ bounded_multi_indices N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem two_mem_valuation_locus {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ valuation_locus D δ q u := by
  unfold valuation_locus w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations
  rw [List.cons_append]
  exact head_mem_bounded_indices 400 (by norm_num) 2 _

theorem eq_of_first_coord_eq_of_order_eq (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : eta_100 a = eta_100 b)
    (ho : sum_109 a = sum_109 b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [eta_100] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [sum_109] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem valuation_two_eq_across_vertices {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (x y : C.V) :
    (C.S x).wei_121 2 = (C.S y).wei_121 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have finite_criterion_of_specialization : ∀ (z : C.V) d, sum_109 ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, eta_100 ((C.S z).wei_121 2) = eta_100 ((C.S C.root).wei_121 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (two_mem_valuation_locus D _ _ u)).2.1
      simp only [finite_criterion_of_specialization, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply eq_of_first_coord_eq_of_order_eq _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).sum_compl_eq_zero_1 2, (C.S y).sum_compl_eq_zero_1 2]


theorem log_derivative_div_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem weighted_seventh_power_max_le {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have h_loc_21023 : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left h_loc_21023 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left h_loc_21023 _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem small_first_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * n746359 w u) : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u := by
  have ha0 := hu.ne 0
  have harnack_imaginary_part := hu.ne 1
  have polynomial_differentiation := hu.ne 2
  have analytic_germ_condition_holds := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < n746359 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * n746359 w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * n746359 w u := le_trans (le_max_right _ _) hs
  have uniform_point_valuation_bound : w 2 * n746359 w u < n746359 w u := mul_lt_of_lt_one_left hpos h2
  have hei_103 : w (u 0 + u 1) < n746359 w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) uniform_point_valuation_bound
  have h23 : w (u 2 + u 3) < n746359 w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact hei_103
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : n746359 w u = w (u i) := hi
  have h_loc_7165 : w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) uniform_point_valuation_bound) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) uniform_point_valuation_bound) (lt_irrefl _)
    · have a : w (u 2) = n746359 w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = n746359 w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨exists_norm_reduction, h_le_4175⟩ := h_loc_7165
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, h_le_4175, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, h_le_4175, div_le_iff₀ hpos]
    exact h1
  have h_loc_20288 : w (u 2 / u 3) = 1 := by rw [map_div₀, exists_norm_reduction, h_le_4175, div_self hpos.ne']
  have h_loc_5704 : w (u 3 / u 2) = 1 := by rw [map_div₀, exists_norm_reduction, h_le_4175, div_self hpos.ne']
  have h_le_880 : exists_integral_adjoint_separator D (u 0 / u 1) = exists_integral_adjoint_separator D (u 0 / u 3) - exists_integral_adjoint_separator D (u 1 / u 3) := by
    rw [log_derivative_div_3 D ha0 harnack_imaginary_part, log_derivative_div_3 D ha0 analytic_germ_condition_holds,
      log_derivative_div_3 D harnack_imaginary_part analytic_germ_condition_holds]
    ring
  have h_loc_2940 : exists_integral_adjoint_separator D (u 2 / u 3) =
      -((u 0 / u 3) * exists_integral_adjoint_separator D (u 0 / u 3) + (u 1 / u 3) * exists_integral_adjoint_separator D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [log_derivative_div_3 D polynomial_differentiation analytic_germ_condition_holds, log_derivative_div_3 D ha0 analytic_germ_condition_holds,
      log_derivative_div_3 D harnack_imaginary_part analytic_germ_condition_holds]
    unfold exists_integral_adjoint_separator
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (exists_integral_adjoint_separator D (u 0 / u 1)) ≤ max (w (exists_integral_adjoint_separator D (u 0 / u 3))) (w (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [h_le_880]
    exact w.map_sub _ _
  have hz : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3)))
      (w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3))) := by
    rw [h_loc_2940, map_mul, h_loc_5704, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3)) (u 1 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := weighted_seventh_power_max_le h2 hα hβ ht hz
  have h_loc_17818 : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← h_le_4175, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have h_mem_1088 : pp D w u 2 3 = w (u 2 / u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← h_le_4175, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_loc_24590 : pp D w u 0 3 = w (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← h_le_4175, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_loc_12645 : pp D w u 1 3 = w (u 1 / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← h_le_4175, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at h_loc_17818
  rw [map_mul, map_pow, h_loc_20288, one_mul] at h_mem_1088
  rw [map_mul, map_pow] at h_loc_24590 h_loc_12645
  have hM : 0 < max (w (u 0 / u 3) * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7) := by
    rcases hu.mat_109 with ⟨j, k, hjk⟩
    by_contra h_le_5681
    push Not at h_le_5681
    have hg0 : exists_integral_adjoint_separator D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans h_le_5681) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left analytic_germ_condition_holds)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : exists_integral_adjoint_separator D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans h_le_5681) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left analytic_germ_condition_holds)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left harnack_imaginary_part
    have hg2 : exists_integral_adjoint_separator D (u 2 / u 3) = 0 := by rw [h_loc_2940, hg0, hg1]; ring
    have he : ∀ m, exists_integral_adjoint_separator D (u m) = exists_integral_adjoint_separator D (u 3) := by
      intro m
      fin_cases m
      · rw [log_derivative_div_3 D ha0 analytic_germ_condition_holds, sub_eq_zero] at hg0; exact hg0
      · rw [log_derivative_div_3 D harnack_imaginary_part analytic_germ_condition_holds, sub_eq_zero] at hg1; exact hg1
      · rw [log_derivative_div_3 D polynomial_differentiation analytic_germ_condition_holds, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = exists_integral_adjoint_separator D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [log_derivative_div_3 D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [h_loc_24590, h_loc_12645] at hep
  rw [h_loc_17818, h_mem_1088]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def local_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ WeightedFiberEstimate 2 w δ ∧ QuadraticValuationEstimates w δ q ∧ wit_100 D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, valuation_constraint D w δ q (u ∘ σ) E → exists_fixed_tripotent_of_idempotent w (u ∘ σ) E ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) ∧
  w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u ∧ w (lam D (ordered_tuple_of_valuation_lt w u)) = L ∧ L ≠ 0 ∧ sum_109 L = 0 ∧
  w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ sum_109 Θ = 0 ∧ Θ < 1

theorem no_unique_maximal_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < n746359 w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : n746359 w u = w (u m) := hm
  have lie_103 : n746359 w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < n746359 w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w lie_103 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases h_le_3771 : m = d
  · subst h_le_3771
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m h_le_3771
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem exists_submaximal_pair {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (wed_100 : v 0 ≠ 0) (h : scaled_from_cols_weight_le w v < 1) :
    (w (v 0) < n746359 w v ∧ w (v 1) < n746359 w v) ∨ (w (v 2) < n746359 w v ∧ w (v 3) < n746359 w v) := by
  have hN : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 wed_100)
    (weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w v 0)
  unfold scaled_from_cols_weight_le at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem block_height_lt_one_or_all_maximal {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (w : Valuation F Γ)
    (hT : ¬ SquareCornerBounds D w v → scaled_from_cols_weight_le w v < 1) :
    scaled_from_cols_weight_le w v < 1 ∨ ∀ a, w (v a) = n746359 w v := by
  by_cases hn : SquareCornerBounds D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have h_loc_17818 : w (v 0) = w (v 1) := by
      by_contra eva_108
      rw [Valuation.map_add_of_distinct_val w eva_108] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := wed_100.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have h_loc_24669 : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have h_mem_1088 : w (v 2) = w (v 3) := by
      by_contra eva_108
      rw [Valuation.map_add_of_distinct_val w eva_108] at h_loc_24669
      exact absurd h_loc_24669 (not_lt.2 (le_max_right _ _))
    have hN : 0 < n746359 w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (wed_100.ne 0))
      (weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w v 0)
    by_cases hb : w (v 1) = n746359 w v ∧ w (v 3) = n746359 w v
    · right
      intro a
      fin_cases a
      · exact h_loc_17818.trans hb.1
      · exact hb.1
      · exact h_mem_1088.trans hb.2
      · exact hb.2
    · left
      unfold scaled_from_cols_weight_le
      rw [div_lt_one₀ hN, h_loc_17818, h_mem_1088, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w v 3) h)
  · exact Or.inl (hT hn)

theorem pp_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [weight_gap_estimate_of_height_bound.log_derivative_div_chain D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (exists_integral_adjoint_separator D (u a / u b))) (w (exists_integral_adjoint_separator D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (exists_integral_adjoint_separator D (u a / u b) + exists_integral_adjoint_separator D (u b / u c)) ≤ w (exists_integral_adjoint_separator D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (exists_integral_adjoint_separator D (u a / u b) + exists_integral_adjoint_separator D (u b / u c)) ≤ w (exists_integral_adjoint_separator D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem pair_max_of_uniform_values {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u)
    (h1 : pp D w u 0 1 < w_arith.LevelSeven_1.f670928 D w u) (h2 : pp D w u 0 2 < w_arith.LevelSeven_1.f670928 D w u)
    (h3 : pp D w u 0 3 < w_arith.LevelSeven_1.f670928 D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < w_arith.LevelSeven_1.f670928 D w u := by
    have h_loc_19828 : pp D w u 0 0 < w_arith.LevelSeven_1.f670928 D w u := by
      rw [weight_gap_estimate_of_height_bound.pp_diag_eq_zero D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [h_loc_19828, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < w_arith.LevelSeven_1.f670928 D w u := fun a b =>
    lt_of_le_of_lt (pp_le_max D w hu hN a 0 b)
      (max_lt (by rw [weight_gap_estimate_of_height_bound.pp_comm_of_ne_zero_1 D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < w_arith.LevelSeven_1.f670928 D w u := lt_of_le_of_lt bot_le h1
  have hs : w_arith.LevelSeven_1.f670928 D w u < w_arith.LevelSeven_1.f670928 D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem distinct_partition_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = n746359 w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D w u)
    (hj : w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) < w_arith.LevelSeven_1.f670928 D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < w_arith.LevelSeven_1.f670928 D w u → pp D w u b c < w_arith.LevelSeven_1.f670928 D w u →
      pp D w u a c < w_arith.LevelSeven_1.f670928 D w u := fun a b c h h' =>
    lt_of_le_of_lt (pp_le_max D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < w_arith.LevelSeven_1.f670928 D w u → pp D w u b a < w_arith.LevelSeven_1.f670928 D w u :=
    fun a b h => by rw [weight_gap_estimate_of_height_bound.pp_comm_of_ne_zero_1 D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [w_arith.LevelSeven_1.o153732, mul_eq_map_inv_of_inv_eq, weight_gap_estimate_of_height_bound.pair_value_perm, swap_apply_def] at hi hj hij
  · exact pair_max_of_uniform_values D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact pair_max_of_uniform_values D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact pair_max_of_uniform_values D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact pair_max_of_uniform_values D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact pair_max_of_uniform_values D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact pair_max_of_uniform_values D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem small_block_pair_exclusion {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq i u) < 1) (hj : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq j u) < 1) : False := by
  have hi' := exists_submaximal_pair w ((weight_gap_estimate_of_height_bound.generic_relations_permute_1 hu (swap 1 i.succ)).ne 0) hi
  have hj' := exists_submaximal_pair w ((weight_gap_estimate_of_height_bound.generic_relations_permute_1 hu (swap 1 j.succ)).ne 0) hj
  have key := no_unique_maximal_coordinate hu w
  rw [weight_gap_estimate_of_height_bound.valuation_max_reindex] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem transformed_height_gap_of_corner_bounds : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → WeightedFiberEstimate 2 w δ → QuadraticValuationEstimates w δ q → wit_100 D w δ q u → ∀ i j : Fin 3,
    w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq i u) < w_arith.LevelSeven_1.f670928 D w u →
    w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq j u) < w_arith.LevelSeven_1.f670928 D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, w_arith.LevelSeven_1.o153732 D w (mul_eq_map_inv_of_inv_eq k u) < w_arith.LevelSeven_1.f670928 D w u →
      scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq k u) < 1 ∨ ∀ a, w (u a) = n746359 w u := by
    intro k hk
    have hs : w_arith.LevelSeven_1.Com_101 D (mul_eq_map_inv_of_inv_eq k u) := weight_gap_estimate_of_height_bound.generic_relations_permute_1 hu (swap 1 k.succ)
    have hep : w_arith.LevelSeven_1.f670928 D w (mul_eq_map_inv_of_inv_eq k u) = w_arith.LevelSeven_1.f670928 D w u :=
      weight_gap_estimate_of_height_bound.level_seven_bound_perm D w u _
    have ht := hG.1.2.2.2.2.2 K F D (mul_eq_map_inv_of_inv_eq k u) hs w δ q h2 hA hF
      (weight_gap_estimate_of_height_bound.permuted_valuation_bound hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases block_height_lt_one_or_all_maximal hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show n746359 w (mul_eq_map_inv_of_inv_eq k u) = n746359 w u from weight_gap_estimate_of_height_bound.valuation_max_reindex w u _] at e
      simpa only [mul_eq_map_inv_of_inv_eq, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | h_loc_11437
  · rcases key j hj with hsj | h_loc_8813
    · exact small_block_pair_exclusion hu w hij hsi hsj
    · exact distinct_partition_estimate D w hu.ne h_loc_8813 hij hi hj
  · exact distinct_partition_estimate D w hu.ne h_loc_11437 hij hi hj

theorem zero_transform_eq_self {F : Type} (u : Fin 4 → F) : mul_eq_map_inv_of_inv_eq 0 u = u := by
  funext i
  simp [mul_eq_map_inv_of_inv_eq]

theorem directional_pair_gap {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : w_arith.LevelSeven_1.pp D S.wei_121 u a.1 a.2 < w_arith.LevelSeven_1.pp D S.wei_121 u b.1 b.2) :
    w_arith.LevelSeven_1.pp D (S.w d) u a.1 a.2 < w_arith.LevelSeven_1.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, w_arith.LevelSeven_1.pp D v u a.1 a.2 < w_arith.LevelSeven_1.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * exists_integral_adjoint_separator D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * exists_integral_adjoint_separator D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold w_arith.LevelSeven_1.pp
    have h0 : 0 < n746359 v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact weight_gap_estimate_of_height_bound.strict_base_order_lifts S d h

theorem permuted_fiber_gap {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : w_arith.LevelSeven_1.o153732 D S.wei_121 (u ∘ σ) < w_arith.LevelSeven_1.f670928 D S.wei_121 u) :
    w_arith.LevelSeven_1.o153732 D (S.w d) (u ∘ σ) < w_arith.LevelSeven_1.f670928 D (S.w d) u := by
  unfold w_arith.LevelSeven_1.o153732 w_arith.LevelSeven_1.f670928 at h ⊢
  rw [edge_weight_bound_of_scaled_height.pair_weight_comp_perm_2, edge_weight_bound_of_scaled_height.pair_weight_comp_perm_2] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (directional_pair_gap S d hu (σ 0, σ 1) c hc.1)
    (directional_pair_gap S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem height_gap_of_block_le_two {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : scaled_from_cols_weight_le w u ≤ w 2) :
    w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u := by
  have h0 : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold scaled_from_cols_weight_le at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact small_first_pair_estimate hu w h2 h
  · have hA : w_arith.LevelSeven_1.Com_101 D (exi_116 u) := by
      rw [weight_gap_estimate_of_height_bound.tuple_swap_eq_comp]
      exact weight_gap_estimate_of_height_bound.generic_comp_perm hu _
    have hm : max (w (exi_116 u 0)) (w (exi_116 u 1)) ≤ w 2 * n746359 w (exi_116 u) := by
      rw [weight_gap_estimate_of_height_bound.four_max_swap_blocks]
      exact h
    have := small_first_pair_estimate hA w h2 hm
    rwa [weight_gap_estimate_of_height_bound.invariant_swap_blocks, weight_gap_estimate_of_height_bound.tuple_swap_eq_comp,
      weight_gap_estimate_of_height_bound.level_seven_bound_perm] at this

theorem fiber_relations_local_estimate (hG : IsFiniteOrbitCover) (hQ : local_section_bound) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    (h_loc_14065 : four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : w_arith.LevelSeven_1.o153732 D ((C.S y).w d0) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d0) u) :
    w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u := by
  obtain ⟨q0, tan_101⟩ := (weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u hu h_loc_14065 B hB C y).1
  have hei_109 := ((weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u hu h_loc_14065 B hB C y).2 q0 tan_101).1
  obtain ⟨t, ht, -⟩ := C.empty_set_condition y
  have exists_chain_preimage : Flat u (C.S y) := ((hQ K F D u hu h_loc_14065 B hB C).1.2 y).1
  have hz : exists_transformed_value_lt_threshold D (C.S y).wei_121 u := by
    by_contra hn
    have szp_100 : ∀ d, ¬ exists_transformed_value_lt_threshold D ((C.S y).w d) u := by
      by_cases hO : pair_sum_valuation_lt_threshold (C.S y).wei_121 u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ tan_101 (C.frob y) hei_109 hn
          hO).2 exists_chain_preimage
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ tan_101 (C.frob y) hei_109 hn
          hO).2 exists_chain_preimage).1
    exact szp_100 d0 ⟨0, by rw [zero_transform_eq_self]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have h_loc_2026 := permuted_fiber_gap (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have eval2_smul_of_is_homogeneous := weight_gap_estimate_of_height_bound.direction_two_lt_one (C.S y) d0
  have h_loc_10556 := (weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover hG hQ K F D u hu h_loc_14065 B hB C y d0).1
  have hj0 : j = 0 := transformed_height_gap_of_corner_bounds hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) eval2_smul_of_is_homogeneous
    ((C.S y).ap d0) (C.frob y d0) h_loc_10556 j 0 h_loc_2026 (by rw [zero_transform_eq_self]; exact h0)
  subst hj0
  rw [zero_transform_eq_self] at hj
  refine ⟨hj, fun d => ?_⟩
  have := permuted_fiber_gap (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem edge_test_set_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) :
    w_arith.LevelSeven_1.o153732 D ((C.S y').w d') u < w_arith.LevelSeven_1.f670928 D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, h_loc_17865⟩ := C.edge _ _ hE
  have hT : valuation_pair_set_condition ((C.S y).w d) ((C.S y').w d')
      (valuation_locus D ((C.S y).δ d) (C.q y d) u) len := h_loc_17865
  unfold w_arith.LevelSeven_1.o153732 w_arith.LevelSeven_1.f670928 at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (edge_weight_bound_of_scaled_height.pair_comparison_transfer hT hu (0, 1) c hc.1)
    (edge_weight_bound_of_scaled_height.pair_comparison_transfer hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem exists_local_direction_bound : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have exists_square_parameter_configuration : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (w_arith.LevelSeven_1.o153732 D (C.S a).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S a).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S a).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S a).w e) u) →
      (w_arith.LevelSeven_1.o153732 D (C.S b).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S b).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S b).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact fiber_relations_local_estimate hG hQ h_loc_22023 h_loc_14065 hB C b e' (edge_test_set_comparison h_loc_22023.ne C hE (ha.2 e))
  have h_mem_1760 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (w_arith.LevelSeven_1.o153732 D (C.S a).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S a).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S a).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S a).w e) u) →
      (w_arith.LevelSeven_1.o153732 D (C.S b).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S b).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S b).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact exists_square_parameter_configuration _ _ hbc ih
  have hlo_120 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := fiber_relations_local_estimate hG hQ h_loc_22023 h_loc_14065 hB C x d
    (height_gap_of_block_le_two h_loc_22023 _ (weight_gap_estimate_of_height_bound.direction_two_lt_one (C.S x) d) hxd)
  have h_le_7967 := h_mem_1760 x C.root (hlo_120 x (C.conn x)) hPx
  exact h_mem_1760 C.root y (C.conn y) h_le_7967

theorem log_deriv_mul_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem log_deriv_div_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    exists_integral_adjoint_separator D (g / h) = exists_integral_adjoint_separator D g - exists_integral_adjoint_separator D h := by
  have h1 : exists_integral_adjoint_separator D (g / h * h) = exists_integral_adjoint_separator D (g / h) + exists_integral_adjoint_separator D h :=
    log_deriv_mul_8 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem valuation_log_deriv_div_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (exists_integral_adjoint_separator D (g / h)) = w (exists_integral_adjoint_separator D (h / g)) := by
  rw [log_deriv_div_2 D hg hh, log_deriv_div_2 D hh hg, ← Valuation.map_neg, neg_sub]

theorem valuation_log_deriv_div_triangle {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (exists_integral_adjoint_separator D (a / c)) ≤ max (w (exists_integral_adjoint_separator D (a / b))) (w (exists_integral_adjoint_separator D (b / c))) := by
  have e : exists_integral_adjoint_separator D (a / c) = exists_integral_adjoint_separator D (a / b) + exists_integral_adjoint_separator D (b / c) := by
    rw [log_deriv_div_2 D ha hc, log_deriv_div_2 D ha hb, log_deriv_div_2 D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem le_of_mul_le_mul_left_3 {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem mul_lt_mul_left_of_ne_zero_3 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (le_of_mul_le_mul_left_3 hc e.le |>.antisymm (le_of_mul_le_mul_left_3 hc e.ge))

theorem pow_succ_strict_mono {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := mul_lt_mul_left_of_ne_zero_3 (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem le_of_seventh_pow_le {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (pow_succ_strict_mono hc 6) h

theorem pp_comm_of_forall_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : w_arith.LevelSeven_1.pp D w u i j = w_arith.LevelSeven_1.pp D w u j i := by
  unfold w_arith.LevelSeven_1.pp
  simp only [Valuation.map_mul, Valuation.map_pow, valuation_log_deriv_div_swap D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem diagonal_pair_value_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : w_arith.LevelSeven_1.pp D w u i i = 0 := by
  unfold w_arith.LevelSeven_1.pp exists_integral_adjoint_separator
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem same_block_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    w_arith.LevelSeven_1.pp D w u i j ≤ w_arith.LevelSeven_1.o153732 D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [diagonal_pair_value_zero D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [pp_comm_of_forall_ne_zero D w hu]; exact le_max_left _ _)
    | (rw [pp_comm_of_forall_ne_zero D w hu]; exact le_max_right _ _)

theorem log_deriv_bound_change_denominator {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (exists_integral_adjoint_separator D (u i / u k)) ≤ w (exists_integral_adjoint_separator D (u i' / u k'))) :
    w_arith.LevelSeven_1.pp D w u i k ≤ w_arith.LevelSeven_1.pp D w u i' k' := by
  unfold w_arith.LevelSeven_1.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem weighted_pp_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (exists_integral_adjoint_separator D (u i / u k)) ≤ w (exists_integral_adjoint_separator D (u i / u j))) :
    w_arith.LevelSeven_1.pp D w u i k * w (u j) ≤ n746359 w u * w_arith.LevelSeven_1.pp D w u i j := by
  unfold w_arith.LevelSeven_1.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (exists_integral_adjoint_separator D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ n746359 w u * (w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7) := by gcongr

theorem lt_of_scaled_mul_le {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (le_of_mul_le_mul_left_3 hM key)

theorem pair_value_lt_of_reference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k com_109 : Fin 4} {s : Γ}
    (hpi : w_arith.LevelSeven_1.pp D w u i i0 < s ^ 2 * w_arith.LevelSeven_1.f670928 D w u)
    (hpk : w_arith.LevelSeven_1.pp D w u k com_109 < s ^ 2 * w_arith.LevelSeven_1.f670928 D w u)
    (hia : w (u i) ≤ w (u i0)) (residue_matrix_finset_property : w (u k) ≤ w (u com_109))
    (hsa : s * n746359 w u ≤ w (u i0)) (qua_113 : s * n746359 w u ≤ w (u com_109)) (hs1 : s ≤ 1) :
    w_arith.LevelSeven_1.pp D w u i k < w_arith.LevelSeven_1.f670928 D w u ∨
      w_arith.LevelSeven_1.pp D w u i k ≤ w_arith.LevelSeven_1.pp D w u i0 com_109 := by
  have t1 := valuation_log_deriv_div_triangle D w (hu i) (hu i0) (hu k)
  have t2 := valuation_log_deriv_div_triangle D w (hu i0) (hu com_109) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (lt_of_scaled_mul_le (weighted_pp_comparison D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (log_deriv_bound_change_denominator D w u hia residue_matrix_finset_property h2)
    · left
      rw [pp_comm_of_forall_ne_zero D w hu i k]
      have h3 : w (exists_integral_adjoint_separator D (u k / u i)) ≤ w (exists_integral_adjoint_separator D (u k / u com_109)) := by
        rw [valuation_log_deriv_div_swap D w (hu k) (hu i), valuation_log_deriv_div_swap D w (hu k) (hu com_109)]
        exact h2
      exact lt_of_scaled_mul_le (weighted_pp_comparison D w u h3) hpk qua_113 hs1
        ((Valuation.ne_zero_iff w).2 (hu com_109))

theorem pair_lower_scale_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j eventually_eq_of_equal_invariants : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u eventually_eq_of_equal_invariants)) (hc : w (u eventually_eq_of_equal_invariants) ≠ 0) (hs : s * n746359 w u ≤ w (u eventually_eq_of_equal_invariants)) (hs1 : s ≤ 1)
    (hlt : w_arith.LevelSeven_1.pp D w u eventually_eq_of_equal_invariants j < s ^ 2 * (s * L ^ 7)) : w (exists_integral_adjoint_separator D (u eventually_eq_of_equal_invariants / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : n746359 w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ eventually_eq_of_equal_invariants)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (exists_integral_adjoint_separator D (u eventually_eq_of_equal_invariants / u j)) ^ 7 ≤ w_arith.LevelSeven_1.pp D w u eventually_eq_of_equal_invariants j := by
    unfold w_arith.LevelSeven_1.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (exists_integral_adjoint_separator D (u eventually_eq_of_equal_invariants / u j)) ^ 7 * n746359 w u ^ 2
        = (s * n746359 w u) * (s * n746359 w u) * w (exists_integral_adjoint_separator D (u eventually_eq_of_equal_invariants / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u eventually_eq_of_equal_invariants) * w (u eventually_eq_of_equal_invariants) * w (exists_integral_adjoint_separator D (u eventually_eq_of_equal_invariants / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (exists_integral_adjoint_separator D (u eventually_eq_of_equal_invariants / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem mul_div_max_sq_eq_min_ratio (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem ordered_first_pair_max_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ ordered_tuple_of_valuation_lt w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [ordered_tuple_of_valuation_lt, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [ordered_tuple_of_valuation_lt, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem ordered_second_pair_max_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ com_109 : Fin 4, (com_109 = 2 ∨ com_109 = 3) ∧ ordered_tuple_of_valuation_lt w u 3 = u com_109 ∧ w (u 2) ≤ w (u com_109) ∧
      w (u 3) ≤ w (u com_109) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [ordered_tuple_of_valuation_lt, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [ordered_tuple_of_valuation_lt, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem level_seven_gap_estimate : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → WeightedFiberEstimate 2 w δ → QuadraticValuationEstimates w δ q → wit_100 D w δ q u →
    w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u →
    w (lam D (ordered_tuple_of_valuation_lt w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (exists_integral_adjoint_separator D (u i / u k)) = w (lam D (ordered_tuple_of_valuation_lt w u))) ∧
    w_arith.LevelSeven_1.f670928 D w u = scaled_from_cols_weight_le w u * w (lam D (ordered_tuple_of_valuation_lt w u)) ^ 7 ∧
    w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≤ scaled_from_cols_weight_le w u ^ 28 * w (lam D (ordered_tuple_of_valuation_lt w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 h_loc_15843 h_le_5518 h_le_2504 hnn
  obtain ⟨pol_110, polynomial_relation_iff, combined_bound_eq⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 h_loc_15843 h_le_5518 h_le_2504 hnn
  have eva_108 := hu.ne
  obtain ⟨i0, mul_vec_mem_kernel, hs1, h_ne_zero_861, hA1⟩ := ordered_first_pair_max_1 w u
  obtain ⟨com_109, matrix_comparison_of_local_data, h_le_7763, submodule_independence, finite_module_eq⟩ := ordered_second_pair_max_1 w u
  have homogeneous_pred : lam D (ordered_tuple_of_valuation_lt w u) = exists_integral_adjoint_separator D (u i0 / u com_109) := by
    show exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 1 / ordered_tuple_of_valuation_lt w u 3) = _
    rw [hs1, h_le_7763]
  rw [homogeneous_pred]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 i0)
  have analytic_polynomial_condition_of_special_linear : w (u com_109) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 com_109)
  have h_loc_7427 : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le h_ne_zero_861 hA1) (by rcases mul_vec_mem_kernel with h | h <;> rw [h] <;> simp)
  have h_loc_3232 : max (w (u 2)) (w (u 3)) = w (u com_109) :=
    le_antisymm (max_le submodule_independence finite_module_eq) (by rcases matrix_comparison_of_local_data with h | h <;> rw [h] <;> simp)
  have hM : n746359 w u = max (w (u i0)) (w (u com_109)) := by
    rw [← h_loc_7427, ← h_loc_3232]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ n746359 w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have h_loc_24394 : n746359 w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have aev_102 : scaled_from_cols_weight_le w u = min (w (u i0)) (w (u com_109)) / n746359 w u := by
    unfold scaled_from_cols_weight_le; rw [h_loc_7427, h_loc_3232]
  have h_ne_zero_680 : min (w (u i0)) (w (u com_109)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u com_109)) with h | h <;> rw [h] <;> assumption
  have hsa : scaled_from_cols_weight_le w u * n746359 w u ≤ w (u i0) := by
    rw [aev_102, div_mul_cancel₀ _ h_loc_24394]; exact min_le_left _ _
  have qua_113 : scaled_from_cols_weight_le w u * n746359 w u ≤ w (u com_109) := by
    rw [aev_102, div_mul_cancel₀ _ h_loc_24394]; exact min_le_right _ _
  have exists_bounded_automorphy_factor_1 : scaled_from_cols_weight_le w u ≤ 1 := by
    rw [aev_102, div_le_iff₀ (zero_lt_iff.2 h_loc_24394), one_mul, hM]; exact min_le_max
  have hsne : scaled_from_cols_weight_le w u ≠ 0 := by rw [aev_102]; exact div_ne_zero h_ne_zero_680 h_loc_24394
  have h_loc_23274 : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u com_109) →
      w_arith.LevelSeven_1.pp D w u i k = scaled_from_cols_weight_le w u * w (exists_integral_adjoint_separator D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold w_arith.LevelSeven_1.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [aev_102, hM]
    exact mul_div_max_sq_eq_min_ratio _ _ _
  have h_loc_1735 : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have h_le_331 : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u com_109) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have h_loc_16502 : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w_arith.LevelSeven_1.pp D w u i k < w_arith.LevelSeven_1.f670928 D w u ∨
        w_arith.LevelSeven_1.pp D w u i k ≤ w_arith.LevelSeven_1.pp D w u i0 com_109 := fun i k hi hk =>
    pair_value_lt_of_reference_bound D w eva_108
      (lt_of_le_of_lt (same_block_pair_bound D w eva_108 (Or.inl ⟨hi, mul_vec_mem_kernel⟩)) pol_110)
      (lt_of_le_of_lt (same_block_pair_bound D w eva_108 (Or.inr ⟨hk, matrix_comparison_of_local_data⟩)) pol_110)
      (h_loc_1735 i hi) (h_le_331 k hk) hsa qua_113 exists_bounded_automorphy_factor_1
  have h_loc_7251 : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have szp_100 : ∀ c : Fin 4 × Fin 4, w_arith.LevelSeven_1.pp D w u c.1 c.2 < w_arith.LevelSeven_1.f670928 D w u ∨
      w_arith.LevelSeven_1.pp D w u c.1 c.2 ≤ w_arith.LevelSeven_1.pp D w u i0 com_109 := by
    rintro ⟨i, k⟩
    rcases h_loc_7251 i with hi | hi <;> rcases h_loc_7251 k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (same_block_pair_bound D w eva_108 (Or.inl ⟨hi, hk⟩)) hnn)
    · exact h_loc_16502 i k hi hk
    · rw [pp_comm_of_forall_ne_zero D w eva_108]; exact h_loc_16502 k i hk hi
    · exact Or.inl (lt_of_le_of_lt (same_block_pair_bound D w eva_108 (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : w_arith.LevelSeven_1.f670928 D w u = w_arith.LevelSeven_1.pp D w u i0 com_109 := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
      have hc' : w_arith.LevelSeven_1.f670928 D w u = w_arith.LevelSeven_1.pp D w u c.1 c.2 := hc
      rcases szp_100 c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, com_109))
  have h_le_3187 : w_arith.LevelSeven_1.f670928 D w u = scaled_from_cols_weight_le w u * w (exists_integral_adjoint_separator D (u i0 / u com_109)) ^ 7 := by
    rw [hep]; exact h_loc_23274 i0 com_109 rfl rfl
  have hL : w (exists_integral_adjoint_separator D (u i0 / u com_109)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at h_le_3187
    rw [h_le_3187] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, h_le_3187, ?_⟩
  · intro i k hi hk h0 h1 h2' h_loc_24669
    have hia : w (u i) = w (u i0) :=
      le_antisymm (h_loc_1735 i hi) (by rcases mul_vec_mem_kernel with h | h <;> rw [h] <;> assumption)
    have residue_matrix_finset_property : w (u k) = w (u com_109) :=
      le_antisymm (h_le_331 k hk) (by rcases matrix_comparison_of_local_data with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply le_of_seventh_pow_le
      apply le_of_mul_le_mul_left_3 hsne
      rw [← h_loc_23274 i k hia residue_matrix_finset_property, ← h_le_3187]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w_arith.LevelSeven_1.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (exists_integral_adjoint_separator D (u i0 / u i)) < w (exists_integral_adjoint_separator D (u i0 / u com_109)) := by
        apply pair_lower_scale_estimate D w u hia ha0 hsa exists_bounded_automorphy_factor_1
        rw [← h_le_3187]
        exact lt_of_le_of_lt (same_block_pair_bound D w eva_108 (Or.inl ⟨mul_vec_mem_kernel, hi⟩)) pol_110
      have hy : w (exists_integral_adjoint_separator D (u com_109 / u k)) < w (exists_integral_adjoint_separator D (u i0 / u com_109)) := by
        apply pair_lower_scale_estimate D w u residue_matrix_finset_property analytic_polynomial_condition_of_special_linear qua_113 exists_bounded_automorphy_factor_1
        rw [← h_le_3187]
        exact lt_of_le_of_lt (same_block_pair_bound D w eva_108 (Or.inr ⟨matrix_comparison_of_local_data, hk⟩)) pol_110
      have t1 := valuation_log_deriv_div_triangle D w (eva_108 i0) (eva_108 i) (eva_108 com_109)
      have t2 := valuation_log_deriv_div_triangle D w (eva_108 i) (eva_108 k) (eva_108 com_109)
      rw [valuation_log_deriv_div_swap D w (eva_108 k) (eva_108 com_109)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≤ (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 14 := by
      by_cases hN : w_arith.LevelSeven_1.SquareCornerBounds D w u
      · obtain ⟨hR, hjs, -, -⟩ := combined_bound_eq hN
        rw [hR]
        calc (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 8
            ≤ (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 6 * (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 8 := by
              gcongr
          _ = (scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u) ^ 14 := by rw [← pow_add]
      · exact ((polynomial_relation_iff hN).2).le
    rw [h_le_3187] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem normalized_log_deriv_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (qua_113 : s ≤ w b / N)
    (h : w (a * b * exists_integral_adjoint_separator D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (exists_integral_adjoint_separator D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * exists_integral_adjoint_separator D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (exists_integral_adjoint_separator D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' qua_113 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (exists_integral_adjoint_separator D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem base_ratio_deriv_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.wei_121 a = S.wei_121 b → S.wei_121 (exists_integral_adjoint_separator D (a / b)) < X) :
    S.wei_121 (exists_integral_adjoint_separator D ((if S.wei_121 b < S.wei_121 a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have homogeneous_component_eq_self_1 : ∀ g : F, g ≠ 0 → S.wei_121 (exists_integral_adjoint_separator D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [exists_integral_adjoint_separator, h0]
  by_cases h1 : S.wei_121 b < S.wei_121 a
  · rw [if_pos h1, if_pos (weight_gap_estimate_of_height_bound.direction_strict_mono_of_base S d h1)]
    exact homogeneous_component_eq_self_1 a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.wei_121 a = S.wei_121 b :=
        le_antisymm (not_lt.1 h1) (weight_bound_mono S d h2.le)
      have e : exists_integral_adjoint_separator D (b / a) = -exists_integral_adjoint_separator D (a / b) := by
        rw [weight_gap_estimate_of_height_bound.integral_adjoint_separator_div_1 hb ha, weight_gap_estimate_of_height_bound.integral_adjoint_separator_div_1 ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact homogeneous_component_eq_self_1 b hb


theorem scale_le_pair_ratios {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    scaled_from_cols_weight_le w u ≤ 1 ∧ scaled_from_cols_weight_le w u ≤ max (w (u 0)) (w (u 1)) / n746359 w u ∧
      scaled_from_cols_weight_le w u ≤ max (w (u 2)) (w (u 3)) / n746359 w u := by
  have hN : n746359 w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ n746359 w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : scaled_from_cols_weight_le w u ≤ max (w (u 0)) (w (u 1)) / n746359 w u :=
    weight_gap_estimate_of_height_bound.div_le_div_right_2 _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, weight_gap_estimate_of_height_bound.div_le_div_right_2 _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / n746359 w u ≤ n746359 w u / n746359 w u := by
        apply weight_gap_estimate_of_height_bound.div_le_div_right_2
        rw [weight_gap_estimate_of_height_bound.four_value_max]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem directional_lam_nonvanishing_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (hL : S.wei_121 (lam D (ordered_tuple_of_valuation_lt S.wei_121 u)) ≠ 0)
    (hei_103 : S.wei_121 (u 0) = S.wei_121 (u 1) → S.wei_121 (exists_integral_adjoint_separator D (u 0 / u 1)) < S.wei_121 (lam D (ordered_tuple_of_valuation_lt S.wei_121 u)))
    (h23 : S.wei_121 (u 2) = S.wei_121 (u 3) → S.wei_121 (exists_integral_adjoint_separator D (u 2 / u 3)) < S.wei_121 (lam D (ordered_tuple_of_valuation_lt S.wei_121 u))) :
    S.w d (lam D (ordered_tuple_of_valuation_lt S.wei_121 u)) = S.w d (lam D (ordered_tuple_of_valuation_lt (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := weight_gap_estimate_of_height_bound.ordered_tuple_coordinates S.wei_121 u
  obtain ⟨-, evr_100, -, def_100⟩ := weight_gap_estimate_of_height_bound.ordered_tuple_coordinates (S.w d) u
  have s1 := base_ratio_deriv_estimate S d (eva_108 0) (eva_108 1) hL hei_103
  have mul_vec_eq_zero_of_det_ne_zero := base_ratio_deriv_estimate S d (eva_108 2) (eva_108 3) hL h23
  rw [← a1, ← evr_100] at s1
  rw [← a3, ← def_100] at mul_vec_eq_zero_of_det_ne_zero
  have nz := weight_gap_estimate_of_height_bound.ordered_tuple_ne_zero S.wei_121 u eva_108
  have h_loc_21373 := weight_gap_estimate_of_height_bound.ordered_tuple_ne_zero (S.w d) u eva_108
  have key : lam D (ordered_tuple_of_valuation_lt (S.w d) u) = lam D (ordered_tuple_of_valuation_lt S.wei_121 u) -
      (exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt S.wei_121 u 1 / ordered_tuple_of_valuation_lt (S.w d) u 1) - exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt S.wei_121 u 3 / ordered_tuple_of_valuation_lt (S.w d) u 3)) := by
    simp only [lam]
    rw [weight_gap_estimate_of_height_bound.integral_adjoint_separator_div_1 (h_loc_21373 1) (h_loc_21373 3),
      weight_gap_estimate_of_height_bound.integral_adjoint_separator_div_1 (nz 1) (nz 3),
      weight_gap_estimate_of_height_bound.integral_adjoint_separator_div_1 (nz 1) (h_loc_21373 1),
      weight_gap_estimate_of_height_bound.integral_adjoint_separator_div_1 (nz 3) (h_loc_21373 3)]
    ring
  have hE := weight_gap_estimate_of_height_bound.direction_strict_mono_of_base S d (Valuation.map_sub_lt _ s1 mul_vec_eq_zero_of_det_ne_zero)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem valuation_le_of_ratio_agreement {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem exists_uniform_directional_gap_1 : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ valuation_locus D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (ordered_tuple_of_valuation_lt (C.S y').wei_121 u)) := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hz
  have eva_108 := h_loc_22023.ne
  have h_loc_16795 := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) =
      (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, tan_101⟩, hei_109⟩ := weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y
    have h_le_2504 := (hei_109 q0 tan_101).1
    have eval2_smul_of_is_homogeneous : (C.S y).wei_121 2 < 1 := weight_gap_estimate_of_height_bound.valuation_two_lt_one (C.S y)
    have hnn := (hz y).1
    have hT := (h_loc_16795 K F D u h_loc_22023 (C.S y).wei_121 (C.S y).δ0 q0 eval2_smul_of_is_homogeneous (C.S y).mul_vec_projection tan_101 h_le_2504 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      level_seven_gap_estimate hG K F D u h_loc_22023 (C.S y).wei_121 (C.S y).δ0 q0 eval2_smul_of_is_homogeneous (C.S y).mul_vec_projection tan_101 h_le_2504 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, qua_113⟩ := scale_le_pair_ratios (C.S y).wei_121 u (eva_108 0)
    apply directional_lam_nonvanishing_transfer (C.S y) d u eva_108 hL
    · intro ht
      refine normalized_log_deriv_bound D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine normalized_log_deriv_bound D _ ht hs1 (qua_113.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have centralizes_rational_vector : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (exists_integral_adjoint_separator D (u i / u k)) = (C.S y).w d (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) ∧
        (C.S y).w d (exists_integral_adjoint_separator D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have eval2_smul_of_is_homogeneous : (C.S y).w d 2 < 1 := by
      rw [weight_gap_estimate_of_height_bound.direction_two_eq_base_1]
      exact weight_gap_estimate_of_height_bound.valuation_two_lt_one _
    obtain ⟨hL, hom, -, -⟩ := level_seven_gap_estimate hG K F D u h_loc_22023 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      eval2_smul_of_is_homogeneous ((C.S y).ap d) (C.frob y d)
      (weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, h_arg_13009, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ valuation_locus D ((C.S y).δ d) (C.q y d) u := fun i j =>
    mem_permuted_relations (div_eq_zero_or_mem_sum_bound (eq_zero_or_mem_relation_span (basic_terms_mem_relations D _ u j j j).2.1)
      (eq_zero_or_mem_relation_span (basic_terms_mem_relations D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (eva_108 j) (eva_108 i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    valuation_le_of_ratio_agreement (fun g hg => (hE g hg).2.2) (eva_108 i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ valuation_locus D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (ordered_tuple_of_valuation_lt (C.S y').wei_121 u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := centralizes_rational_vector y d i k hi hk h0 h1 h2 h3
    refine ⟨exists_integral_adjoint_separator D (u i / u k), mem_permuted_relations
      (eq_zero_or_mem_relation_span (basic_terms_mem_relations D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (centralizes_rational_vector y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with hei_103 | hei_103 <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) hei_103 le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) hei_103 le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl hei_103 h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl hei_103 le_rfl h23

def list_complexity_bound {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem mem_bounded_indices_of_field_expression {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : list_complexity_bound N L g) : g ∈ bounded_multi_indices N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem field_expression_mono {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : list_complexity_bound a L g) : list_complexity_bound b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem field_list_of_mem {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    list_complexity_bound 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem field_list_prop_mul {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : list_complexity_bound a L g) (hh : list_complexity_bound b L h) : list_complexity_bound (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem field_expression_inv {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : list_complexity_bound a L g) : list_complexity_bound a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem field_list_div {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : list_complexity_bound a L g) (hh : list_complexity_bound b L h) : list_complexity_bound (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact field_list_prop_mul hg (field_expression_inv hh)

theorem pow_mem_scaled_degree_bound {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : list_complexity_bound a L g) (n : ℕ) : list_complexity_bound (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact field_list_prop_mul ih hg

theorem coordinate_mem_relation_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := by
  simp only [w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem log_deriv_ratio_mem_test_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : exists_integral_adjoint_separator D (u i / u j) ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := by
  simp only [w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem auxiliary_element_mem_relation_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : distinguished_field_element_5 D δ u ∈ w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u := by
  simp only [w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem ord_one_eq_zero : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, weight_gap_estimate_of_height_bound.order_coe_lex]
  simp

theorem order_nonneg_of_le_one {x : Γ} (hx : eta_100 x = 0) (h : x ≤ 1) : 0 ≤ sum_109 x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [sum_109]
  unfold eta_100 at hx
  unfold sum_109
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem sum_compl_coordinates_mul_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a * b) = sum_109 a + sum_109 b :=
  (weight_gap_estimate_of_height_bound.value_coordinates_mul ha hb).2

theorem order_inv_3 {a : Γ} (ha : a ≠ 0) : sum_109 a⁻¹ = -sum_109 a := by
  have h := sum_compl_coordinates_mul_1 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, ord_one_eq_zero] at h
  linarith

theorem order_div_eq_sub {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : sum_109 (a / b) = sum_109 a - sum_109 b := by
  rw [div_eq_mul_inv, sum_compl_coordinates_mul_1 ha (inv_ne_zero hb), order_inv_3 hb]
  ring

theorem value_order_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => rw [pow_zero, ord_one_eq_zero]; simp
  | succ n ih =>
    rw [pow_succ, sum_compl_coordinates_mul_1 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem directional_field_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B) (S : DirectionalValuationData 2 K F D)
    (period_lattice_transform : F → F) (d : S.Dir) (h : directional_base_condition S period_lattice_transform B d) (w' : Valuation F Γ) :
    0 ≤ sum_109 (S.w d (lam D (ordered_tuple_of_valuation_lt w' u))) := by
  obtain ⟨R, hR, h_le_7125⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, ordered_tuple_of_valuation_lt w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, ordered_tuple_of_valuation_lt w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (ordered_tuple_of_valuation_lt w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (ordered_tuple_of_valuation_lt w' u) = D (ordered_tuple_of_valuation_lt w' u 1 / ordered_tuple_of_valuation_lt w' u 3) / (ordered_tuple_of_valuation_lt w' u 1 / ordered_tuple_of_valuation_lt w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have h_loc_16046 : lam D (ordered_tuple_of_valuation_lt w' u) ∈ R := by rw [hl]; exact R.mul_mem (h_le_7125 _ hU).1 hU'
  exact (h_le_7125 _ h_loc_16046).2.2.2

theorem four_integer_conditions_reduction (hG : IsFiniteOrbitCover) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (h_loc_22023 : w_arith.LevelSeven_1.Com_101 D u)
    (h_loc_14065 : four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q) (hei_109 : wit_100 D w δ q u)
    (hnn : w_arith.LevelSeven_1.o153732 D w u < w_arith.LevelSeven_1.f670928 D w u) (exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) = 0)
    (v : Valuation F Γ) (wed_100 : Place_1 K v) (ht : ∃ t, sum_109 (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → 0 ≤ sum_109 (v (D g))) ∧ -1 ≤ sum_109 (v (D g)) - sum_109 (v g))
    (hT : ∀ g ∈ valuation_locus D δ q u, sum_109 (w g) = sum_109 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ sum_109 (w (lam D (ordered_tuple_of_valuation_lt w u))) := by
  have eva_108 := h_loc_22023.ne
  have hQ : ∀ {N : ℕ} {g : F}, list_complexity_bound N (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ valuation_locus D δ q u := fun h hN => mem_bounded_indices_of_field_expression (field_expression_mono hN h)
  have h_loc_10033 : ∀ i, list_complexity_bound 1 (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ)) (u i) :=
    fun i => field_list_of_mem (List.mem_append_left _ (coordinate_mem_relation_set D δ u i)) (eva_108 i)
  have h_mem_76 : ∀ i j, u i / u j ∈ valuation_locus D δ q u := fun i j =>
    hQ (field_list_div (h_loc_10033 i) (h_loc_10033 j)) (by norm_num)
  have h_loc_3436 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have valuation_eigenvalue_ne_zero : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, ordered_tuple_of_valuation_lt w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, ordered_tuple_of_valuation_lt w u 3 = u i := ⟨_, rfl⟩
  have homogeneous_pred : lam D (ordered_tuple_of_valuation_lt w u) = exists_integral_adjoint_separator D (u a / u b) := by
    rw [show lam D (ordered_tuple_of_valuation_lt w u) = exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 1 / ordered_tuple_of_valuation_lt w u 3) from rfl, ha, hb]
  obtain ⟨h_ne_zero_1224, -, hep, -⟩ := level_seven_gap_estimate hG K F D u h_loc_22023 w δ q h2 hap hfr hei_109 hnn
  rw [homogeneous_pred] at h_ne_zero_1224 hep ⊢
  have h_loc_21076 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0 := (hG.1.2.1 K F D u h_loc_22023 w δ q h2 hap hfr).1
  have h_loc_16795 := hG.1.2.2.2.2.2 K F D u h_loc_22023 w δ q h2 hap hfr hei_109 hnn
  have hnA : n746359 w u = max (w (u a)) (w (u b)) := by
    rw [weight_gap_estimate_of_height_bound.four_value_max, ← weight_gap_estimate_of_height_bound.ordered_first_pair_max w u,
      ← weight_gap_estimate_of_height_bound.ordered_second_pair_max w u, ha, hb]
  have aev_102 : scaled_from_cols_weight_le w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold scaled_from_cols_weight_le
    rw [hnA, ← weight_gap_estimate_of_height_bound.ordered_first_pair_max w u, ← weight_gap_estimate_of_height_bound.ordered_second_pair_max w u,
      ha, hb]
  obtain ⟨k, l, exists_compatible_local_transform, h_arg_581, h_arg_11194⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      scaled_from_cols_weight_le w u = w (u k / u l) ∧ n746359 w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [aev_102, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [aev_102, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have h_le_1850 : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (eva_108 l)), ← h_arg_11194]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (h_mem_76 i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (eva_108 l))] at hv1
  have h_loc_14972 : n746359 v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => h_le_1850 i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have h_loc_10742 : sum_109 (scaled_from_cols_weight_le w u) = sum_109 (v (u k)) - sum_109 (v (u l)) := by
    rw [h_arg_581, (hT _ (h_mem_76 k l)).1, map_div₀, order_div_eq_sub (valuation_eigenvalue_ne_zero (eva_108 k)) (valuation_eigenvalue_ne_zero (eva_108 l))]
  have h_loc_11950 : sum_109 (scaled_from_cols_weight_le w u) = 0 ∨ 7 ≤ sum_109 (scaled_from_cols_weight_le w u) := by
    have h := h_loc_14065 v wed_100 (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [h_loc_10742, ← h_loc_14972]
    exact h
  have h_loc_10578 : u a / u b ≠ 0 := div_ne_zero (eva_108 a) (eva_108 b)
  have eq_zero_of_vanish_on_rays : exists_integral_adjoint_separator D (u a / u b) ≠ 0 := fun h => h_ne_zero_1224 (by rw [h, map_zero])
  have h_loc_16229 : D (u a / u b) ≠ 0 := fun h => eq_zero_of_vanish_on_rays (by simp [exists_integral_adjoint_separator, h])
  have h_mem_1558 : exists_integral_adjoint_separator D (u a / u b) ∈ valuation_locus D δ q u :=
    hQ (field_list_of_mem (List.mem_append_left _ (log_deriv_ratio_mem_test_set D δ u a b)) eq_zero_of_vanish_on_rays)
      (by norm_num)
  have h_loc_21829 : sum_109 (w (exists_integral_adjoint_separator D (u a / u b))) = sum_109 (v (D (u a / u b))) - sum_109 (v (u a / u b)) := by
    rw [(hT _ h_mem_1558).1, show exists_integral_adjoint_separator D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      order_div_eq_sub (valuation_eigenvalue_ne_zero h_loc_16229) (valuation_eigenvalue_ne_zero h_loc_10578)]
  have hvU : sum_109 (v (u a / u b)) = sum_109 (v (u a)) - sum_109 (v (u b)) := by
    rw [map_div₀, order_div_eq_sub (valuation_eigenvalue_ne_zero (eva_108 a)) (valuation_eigenvalue_ne_zero (eva_108 b))]
  have hne_108 : scaled_from_cols_weight_le w u ≠ 0 := by rw [h_arg_581]; exact h_loc_3436 (div_ne_zero (eva_108 k) (eva_108 l))
  have h_ne_zero_1203 : w (exists_integral_adjoint_separator D (u a / u b)) ≠ 0 := h_ne_zero_1224
  set P := scaled_from_cols_weight_le w u * (scaled_from_cols_weight_le w u * w (exists_integral_adjoint_separator D (u a / u b)) ^ 7) with hP
  have h_loc_1307 : scaled_from_cols_weight_le w u * w_arith.LevelSeven_1.f670928 D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero hne_108 (mul_ne_zero hne_108 (pow_ne_zero _ h_ne_zero_1203))
  have exists_matrix_action : sum_109 P = 2 * sum_109 (scaled_from_cols_weight_le w u) + 7 * sum_109 (w (exists_integral_adjoint_separator D (u a / u b))) := by
    rw [hP, sum_compl_coordinates_mul_1 hne_108 (mul_ne_zero hne_108 (pow_ne_zero _ h_ne_zero_1203)),
      sum_compl_coordinates_mul_1 hne_108 (pow_ne_zero _ h_ne_zero_1203), value_order_pow h_ne_zero_1203]
    push_cast
    ring
  have hlo_102 : sum_109 P ≤ 0 := by
    by_cases hN : SquareCornerBounds D w u
    · obtain ⟨hR, hjs, -, -⟩ := h_loc_16795.2.2 hN
      rw [h_loc_1307] at hR hjs
      have h_loc_22763 : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u =
          w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u l ^ 3) := by
        unfold w_arith.LevelSeven_1.valuation_threshold_1
        rw [if_pos hN, h_arg_11194, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [h_loc_22763] at hR hjs
      have lie_103 : w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply h_loc_21076
        rw [hR, h0]
        simp
      have h_loc_16021 : distinguished_field_element_5 D δ u ≠ 0 := by
        intro h0
        apply lie_103
        simp [h0]
      have coordinate_bounds_double_dim : list_complexity_bound 14 (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ))
          ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact field_list_prop_mul (field_list_prop_mul (field_list_prop_mul (field_list_prop_mul
          (field_list_prop_mul (h_loc_10033 0) (h_loc_10033 1)) (h_loc_10033 2)) (h_loc_10033 3))
          (pow_mem_scaled_degree_bound (field_list_of_mem (List.mem_append_left _ (auxiliary_element_mem_relation_set D δ u))
            h_loc_16021) 7)) (pow_mem_scaled_degree_bound (h_loc_10033 l) 3)
      have stable_under_block_det : list_complexity_bound 11 (w_arith.LevelSeven_1.exists_finite_bihomogeneous_relations D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => valuation_parameters D δ q (u ∘ σ))
          (u k / u l * (u k / u l * exists_integral_adjoint_separator D (u a / u b) ^ 7)) :=
        field_list_prop_mul (field_list_div (h_loc_10033 k) (h_loc_10033 l)) (field_list_prop_mul
          (field_list_div (h_loc_10033 k) (h_loc_10033 l)) (pow_mem_scaled_degree_bound (field_list_of_mem
            (List.mem_append_left _ (log_deriv_ratio_mem_test_set D δ u a b)) eq_zero_of_vanish_on_rays) 7))
      have hwP : w (u k / u l * (u k / u l * exists_integral_adjoint_separator D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← h_arg_581]
      have gg := hQ (field_list_div coordinate_bounds_double_dim stable_under_block_det) (by norm_num)
      have hlt : w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * exists_integral_adjoint_separator D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have has_independent_restrictions := order_nonneg_of_le_one (wed_100.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, order_div_eq_sub lie_103 hP0] at has_independent_restrictions
      have h_loc_24773 : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) =
          6 * sum_109 P + 8 * sum_109 (w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, sum_compl_coordinates_mul_1 (pow_ne_zero _ hP0) (pow_ne_zero _ lie_103),
          value_order_pow hP0, value_order_pow lie_103]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := h_loc_16795.2.1 hN
      rw [h_loc_1307] at hR
      rw [hR, value_order_pow hP0] at exists_chain_preimage
      omega
  have h_le_2303 := (hD _ h_loc_16229).2
  have h_loc_22237 : sum_109 (scaled_from_cols_weight_le w u) = 0 := by omega
  have hab : sum_109 (v (u a)) = sum_109 (v (u b)) := by
    rcases exists_compatible_local_transform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ h_loc_16229).1 (by omega)
  omega

theorem exists_vertex_with_directional_gap : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ sum_109 ((C.S y).w d (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u))) := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, wed_100, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact directional_field_comparison hB (C.S y) (C.q y d) d hf (C.S y).wei_121
  · rw [(exists_uniform_directional_gap_1 hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hz).1 y d]
    have exists_chain_preimage : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u h_loc_22023 h_loc_14065 B hB C).1.2 y).1 d
    have eval2_smul_of_is_homogeneous : (C.S y).w d 2 < 1 := by
      rw [weight_gap_estimate_of_height_bound.directional_two]
      exact weight_gap_estimate_of_height_bound.valuation_two_lt_one (C.S y)
    exact four_integer_conditions_reduction hG h_loc_22023 h_loc_14065 eval2_smul_of_is_homogeneous ((C.S y).ap d) (C.frob y d)
      (weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y d).1 ((hz y).2 d) exists_chain_preimage
      v wed_100 ht hD hT

theorem eq_zero_of_nonneg_finsum_zero {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem edge_witness_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
    (g : C.V → F)
    (h_le_937 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ eta_100 ((C.S y').wei_121 (g y')) =
      eta_100 ((C.S y).wei_121 (g y)) - len * (sum_109 ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := h_le_937 y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have exc_100 := (hl h hT).2.1
  simp only at exc_100
  rw [h1, h2, (C.S y').size, (C.S y).size] at exc_100
  exact ⟨len, hlen, exc_100⟩

theorem boundary_order_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
    (g : C.V → F)
    (product_index_transfer : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ sum_109 ((C.S y).w d (g y)))
    (h_le_937 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, eta_100 ((C.S z).wei_121 (g z)) ≤ eta_100 ((C.S y).wei_121 (g y))) (d : (C.S y).Dir) :
    0 ≤ sum_109 ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := edge_witness_estimate C g h_le_937 y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (sum_109 ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (sum_109 ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact product_index_transfer y d he

theorem boundary_order_transfer_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T)
    (g : C.V → F)
    (product_index_transfer : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ sum_109 ((C.S y).w d (g y)))
    (h_le_937 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, eta_100 ((C.S z).wei_121 (g z)) ≤ eta_100 ((C.S y).wei_121 (g y))) :
    (∀ d, sum_109 ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      eta_100 ((C.S y').wei_121 (g y')) = eta_100 ((C.S y).wei_121 (g y)) := by
  have h0 : ∀ d, sum_109 ((C.S y).w d (g y)) = 0 := fun d =>
    eq_zero_of_nonneg_finsum_zero (fun d => sum_109 ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (boundary_order_transfer C g product_index_transfer h_le_937 y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := edge_witness_estimate C g h_le_937 y d y' d' he
  rw [hl, h0 d]
  simp

theorem boundary_value_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : RootedValuationFamily D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (product_index_transfer : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ sum_109 ((C.S y).w d (g y)))
    (h_le_937 : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, eta_100 ((C.S y).wei_121 (g y)) = eta_100 ((C.S C.root).wei_121 (g C.root)) ∧
      ∀ d, sum_109 ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨multiindex_coefficient, h_loc_22616⟩ := Finite.exists_max (fun z => eta_100 ((C.S z).wei_121 (g z)))
  have exists_square_parameter_configuration : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (eta_100 ((C.S a).wei_121 (g a)) = eta_100 ((C.S multiindex_coefficient).wei_121 (g multiindex_coefficient)) ↔
        eta_100 ((C.S b).wei_121 (g b)) = eta_100 ((C.S multiindex_coefficient).wei_121 (g multiindex_coefficient))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, eta_100 ((C.S z).wei_121 (g z)) ≤ eta_100 ((C.S a).wei_121 (g a)) := fun z => ha ▸ h_loc_22616 z
      rw [(boundary_order_transfer_1 C g product_index_transfer h_le_937 a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, eta_100 ((C.S z).wei_121 (g z)) ≤ eta_100 ((C.S b).wei_121 (g b)) := fun z => hb ▸ h_loc_22616 z
      rw [(boundary_order_transfer_1 C g product_index_transfer h_le_937 b hmax).2 d' a d (C.symm _ _ he), hb]
  have scaled_root_bound : ∀ x, (eta_100 ((C.S C.root).wei_121 (g C.root)) = eta_100 ((C.S multiindex_coefficient).wei_121 (g multiindex_coefficient)) ↔
      eta_100 ((C.S x).wei_121 (g x)) = eta_100 ((C.S multiindex_coefficient).wei_121 (g multiindex_coefficient))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (exists_square_parameter_configuration _ _ hbc)
  have hr := (scaled_root_bound multiindex_coefficient).mpr rfl
  intro y
  have hy := (scaled_root_bound y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, eta_100 ((C.S z).wei_121 (g z)) ≤ eta_100 ((C.S y).wei_121 (g y)) := fun z => hy ▸ h_loc_22616 z
  exact (boundary_order_transfer_1 C g product_index_transfer h_le_937 y hmax).1

theorem log_mul_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eta_100 (a * b) = eta_100 a + eta_100 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [eta_100]
  rfl

theorem ord_mul_1 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sum_109 (a * b) = sum_109 a + sum_109 b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem log_pow_nat {a : Γ} (ha : a ≠ 0) (n : ℕ) : eta_100 (a ^ n) = n * eta_100 a := by
  induction n with
  | zero => simp [eta_100]; rfl
  | succ n ih =>
    rw [pow_succ, log_mul_2 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem ord_pow_1 {a : Γ} (ha : a ≠ 0) (n : ℕ) : sum_109 (a ^ n) = n * sum_109 a := by
  induction n with
  | zero => simp [sum_109]; rfl
  | succ n ih =>
    rw [pow_succ, ord_mul_1 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem exists_least_power_scale {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (h_loc_24386 : sum_109 X = 0)
    (h_lt_325 : sum_109 L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ sum_109 Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → sum_109 M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((eta_100 X - 98 * eta_100 L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with h_arg_925
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have h_le_2261 : eta_100 Θ = (eta_100 X - 98 * eta_100 L) / 28 := by simp [h_arg_925, eta_100]
  have h_loc_6292 : sum_109 Θ = 0 := by simp [h_arg_925, sum_109]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → eta_100 (M ^ 28 * L ^ 98) = 28 * eta_100 M + 98 * eta_100 L := fun M hM => by
    rw [log_mul_2 (pow_ne_zero _ hM) (pow_ne_zero _ hL), log_pow_nat hM,
      log_pow_nat hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, h_loc_6292, ?_, fun M hM first_period_eq h_loc_13758 => ?_⟩
  · refine eq_of_first_coord_eq_of_order_eq _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, h_le_2261]; ring
    · rw [ord_mul_1 (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), ord_pow_1 hΘ,
        ord_pow_1 hL, h_loc_6292, h_lt_325, h_loc_24386]
      simp
  · apply FiniteValuationSet.le_of_multiplier_le_1 hΘ hM h_loc_6292 first_period_eq
    have h := FiniteValuationSet.log_value_mono_of_ne_zero hX h_loc_13758
    rw [hPl M hM] at h
    rw [h_le_2261]
    linarith

theorem exists_uniform_direction_bound : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, scaled_from_cols_weight_le ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → sum_109 L = 0 → (∀ y, (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ sum_109 Θ = 0 ∧ Θ ≤ (C.S C.root).wei_121 2 ∧
      ∀ y, w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hx hz L hL h_loc_6854 h_loc_24748
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u h_loc_22023 h_loc_14065 B hB C
  obtain ⟨X, h_loc_5661⟩ := hQ'.1.1
  have hBA := weight_gap_estimate_of_height_bound.base_comparisons hG hQ K F D u h_loc_22023 h_loc_14065 B hB C x d
  have hX : X ≠ 0 := by rw [← h_loc_5661 x]; exact hBA.2
  have h_loc_24386 : sum_109 X = 0 := by
    have hodd : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← h_loc_5661 x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, h_loc_6292, h_le_3862, stable_subspace_of_commuting_span⟩ := exists_least_power_scale hX hL h_loc_24386 h_loc_6854
  have htwo := weight_gap_estimate_of_height_bound.directional_two (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have eval2_smul_of_is_homogeneous : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C x d).1
  have hH := (level_seven_gap_estimate hG K F D u h_loc_22023 ((C.S x).w d) ((C.S x).δ d) (C.q x d) eval2_smul_of_is_homogeneous
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(h_loc_24748 x).2 d, hBA.1, h_loc_5661 x] at hH
  have hle : X ≤ ((C.S C.root).wei_121 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [valuation_two_eq_across_vertices u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, h_loc_6292, stable_subspace_of_commuting_span _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).sum_compl_eq_zero_1 2) hle,
    fun y => ?_⟩
  rw [h_loc_5661 y, h_le_3862]

theorem block_height_eq_of_ordering {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], scaled_from_cols_weight_le w b = scaled_from_cols_weight_le w u := by
  have hl := weight_gap_estimate_of_height_bound.ordered_tuple_pairwise_le w u
  have hs : scaled_from_cols_weight_le w (ordered_tuple_of_valuation_lt w u) = scaled_from_cols_weight_le w u := by
    unfold scaled_from_cols_weight_le
    rw [weight_gap_estimate_of_height_bound.tuple_max_ordered, max_eq_right hl.1, max_eq_right hl.2,
      weight_gap_estimate_of_height_bound.ordered_first_pair_max, weight_gap_estimate_of_height_bound.ordered_second_pair_max]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold scaled_from_cols_weight_le
    rw [weight_gap_estimate_of_height_bound.four_max_swap_blocks]
    show min (max (w (ordered_tuple_of_valuation_lt w u 2)) (w (ordered_tuple_of_valuation_lt w u 3))) (max (w (ordered_tuple_of_valuation_lt w u 0)) (w (ordered_tuple_of_valuation_lt w u 1))) /
      n746359 w (ordered_tuple_of_valuation_lt w u) = _
    rw [min_comm]

theorem ordered_zero_sum_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (hei_103 : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = n746359 w b) (hs : w (b 0 + b 1) < n746359 w b) (hnn : w_arith.LevelSeven_1.o153732 D w b < w_arith.LevelSeven_1.f670928 D w b)
    (hep : w_arith.LevelSeven_1.f670928 D w b = w (b 1 / b 3 * lam D b ^ 7))
    (pol_110 : ¬ SquareCornerBounds D w b → w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b = (scaled_from_cols_weight_le w b * w_arith.LevelSeven_1.f670928 D w b) ^ 14)
    (polynomial_relation_iff : SquareCornerBounds D w b → w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b = (scaled_from_cols_weight_le w b * w_arith.LevelSeven_1.f670928 D w b) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * distinguished_field_element_5 D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have aev_102 := weight_gap_estimate_of_height_bound.block_ratio_eq_valuation_div w hei_103 h23 h3
  have h_loc_25078 : SquareCornerBounds D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [polynomial_relation_iff (h_loc_25078.2 hc), aev_102, hep]
    have h_loc_17818 : w (b 0) = w (b 1) := by
      refine le_antisymm hei_103 (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_mem_1088 := weight_gap_estimate_of_height_bound.last_pair_eq_of_small_sum w hsum h23 h3 hs
    have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ b = w (b 1 * b 1 * b 3 * b 3 * distinguished_field_element_5 D δ b ^ 7 * b 3 ^ 3) := by
      unfold w_arith.LevelSeven_1.valuation_threshold_1
      rw [if_pos (h_loc_25078.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_loc_17818, h_mem_1088]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ SquareCornerBounds D w b := fun h => hc (h_loc_25078.1 h)
    rw [pol_110 hn, aev_102, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem ordered_tuple_threshold_bound : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), local_derivation_bound D w δ q u L Θ → w (u 0 + u 1) < n746359 w u ∧
    ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * distinguished_field_element_5 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, h_loc_15541, hei_109, -, hnn, h_le_5674, hL, -, h_loc_4634, hΘ, -, h_le_1350⟩ := id h
  have eva_108 := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap h_loc_15541 hei_109 hnn
  have hH := level_seven_gap_estimate hG K F D u hu w δ q h2 hap h_loc_15541 hei_109 hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap h_loc_15541).2.1
  have hle := weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w u
  have hnA : n746359 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (eva_108 0))) (hle 0))
  have hs : w (u 0 + u 1) < n746359 w u := by
    by_cases hN : SquareCornerBounds D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have aev_102 := (T.2.1 hN).1
      unfold scaled_from_cols_weight_le at aev_102
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at aev_102
      rcases min_lt_iff.1 aev_102 with hei_103 | h23
      · exact lt_of_le_of_lt (w.map_add _ _) hei_103
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have h_le_5365 : Θ ≤ scaled_from_cols_weight_le w u := by
    have h_le_2129 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [h_loc_4634, h_le_5674] at hR
    have h_loc_20446 : Θ ^ 28 ≤ scaled_from_cols_weight_le w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 h_le_2129)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h_loc_20446
  have hl := weight_gap_estimate_of_height_bound.ordered_tuple_pairwise_le w u
  have h_loc_11950 : ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have h_mem_1245 : ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b → w (b 1 / b 3) = scaled_from_cols_weight_le w u :=
    fun b hb h3 => by
      rw [← weight_gap_estimate_of_height_bound.block_ratio_eq_valuation_div w (h_loc_11950 b hb).1 (h_loc_11950 b hb).2 h3,
        block_height_eq_of_ordering w u b hb]
  have h_loc_13077 : ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h_le_5674
    · exact (weight_gap_estimate_of_height_bound.valuation_lambda_swap_pairs D w _).trans h_le_5674
  have h_lt_325 : w (lam D (ordered_tuple_of_valuation_lt w u)) ≠ 0 := h_le_5674 ▸ hL
  refine ⟨hs, fun b dedekind_bound_of_eliminant h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (h_mem_1245 b dedekind_bound_of_eliminant h3).symm ▸ h_le_5365
  refine ⟨hc1, ?_⟩
  have h_loc_14124 := h_mem_1245 b dedekind_bound_of_eliminant h3
  have hlb := h_loc_13077 b dedekind_bound_of_eliminant
  have h_loc_23609 := h_loc_11950 b dedekind_bound_of_eliminant
  have h_lt_881 : b = ordered_tuple_of_valuation_lt w u ∨ b = exi_116 (ordered_tuple_of_valuation_lt w u) := by simpa using dedekind_bound_of_eliminant
  obtain ⟨σ, h_loc_24878, qua_113, h_loc_25134⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < n746359 w u ∧ w_arith.LevelSeven_1.o153732 D w b = w_arith.LevelSeven_1.o153732 D w u := by
    rcases h_lt_881 with h | h <;> rw [h]
    · exact ⟨_, weight_gap_estimate_of_height_bound.pair_sorting_permutation w u,
        by rw [weight_gap_estimate_of_height_bound.ordered_tuple_first_sum_1]; exact hs,
        weight_gap_estimate_of_height_bound.invariant_ordered_tuple D w eva_108⟩
    · have hss : w_arith.LevelSeven_1.Com_101 D (ordered_tuple_of_valuation_lt w u) := by
        rw [weight_gap_estimate_of_height_bound.pair_sorting_permutation]; exact weight_gap_estimate_of_height_bound.generic_relations_permute_1 hu _
      have e : exi_116 (ordered_tuple_of_valuation_lt w u) 0 + exi_116 (ordered_tuple_of_valuation_lt w u) 1 = -(ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), ordered_tuple_of_valuation_lt w u = u ∘ π :=
        ⟨_, weight_gap_estimate_of_height_bound.pair_sorting_permutation w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [weight_gap_estimate_of_height_bound.tuple_swap_eq_comp, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, weight_gap_estimate_of_height_bound.ordered_tuple_first_sum_1]; exact hs
      · rw [weight_gap_estimate_of_height_bound.invariant_swap_blocks, weight_gap_estimate_of_height_bound.invariant_ordered_tuple D w eva_108]
  subst h_loc_24878
  have hbs : w_arith.LevelSeven_1.Com_101 D (u ∘ σ) := weight_gap_estimate_of_height_bound.generic_relations_permute_1 hu σ
  have h_loc_22730 : wit_100 D w δ q (u ∘ σ) := weight_gap_estimate_of_height_bound.permuted_valuation_bound hsy hei_109 σ
  have hnn' : w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < w_arith.LevelSeven_1.f670928 D w (u ∘ σ) := by
    rw [h_loc_25134, weight_gap_estimate_of_height_bound.level_seven_bound_perm]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_loc_15541 h_loc_22730 hnn'
  have hep : w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [weight_gap_estimate_of_height_bound.level_seven_bound_perm, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      h_loc_14124, h_le_5674]
  have hr := ordered_zero_sum_max D w δ hbs.ne hbs.eq h_loc_23609.1 h_loc_23609.2 h3
    (by rw [weight_gap_estimate_of_height_bound.valuation_max_reindex]; exact qua_113) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, h_loc_4634, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have h_ne_zero_559 : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_loc_20446 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_loc_20446).1 ?_
    apply mul_right_cancel₀ h_ne_zero_559
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_loc_20446).1 ?_
    apply mul_right_cancel₀ h_ne_zero_559
    rw [← hr]

theorem valuation_error_sum_le {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 root_pairing_trichotomy_2 derivative_independence differential_independence_3 : F}
    {M : Γ} (h : X = E - A1 - A2 - root_pairing_trichotomy_2 - derivative_independence - differential_independence_3) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w root_pairing_trichotomy_2 ≤ M) (h4 : w derivative_independence ≤ M) (h5 : w differential_independence_3 ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem sq_le_max_sq {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem normalized_tuple_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (spe_100 : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    valuation_test_element D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * sec_103 D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * exists_integral_adjoint_separator D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * exists_integral_adjoint_separator D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * exists_integral_adjoint_separator D (-a1 / a3) * ((a0 + a1) / a3 * exists_integral_adjoint_separator D ((a0 + a1) / a3)) +
      exists_integral_adjoint_separator D (-a1 / a3) * ((a0 + a1) / a3 * exists_integral_adjoint_separator D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * exists_integral_adjoint_separator D (-a1 / a3) ^ 2 := by
  subst e0 e1 spe_100
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold gram_form_eq_quadratic_of_sum
  field_simp
  ring

theorem integral_adjoint_separator_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : exists_integral_adjoint_separator D (-y) = exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]

theorem automorphy_factor_skew_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : sec_103 D δ g k = -sec_103 D δ k g := by
  unfold sec_103; rw [weight_gap_estimate_of_height_bound.symbol_swap D δ g k]; ring

theorem automorphy_factor_mul_bound_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ (g1 * g2) k - sec_103 D δ g1 k - sec_103 D δ g2 k) ≤ w (exists_integral_adjoint_separator D k) := by
  have e : sec_103 D δ (g1 * g2) k - sec_103 D δ g1 k - sec_103 D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold sec_103; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  calc _ ≤ w 2 * w (exists_integral_adjoint_separator D k) := weight_gap_estimate_of_height_bound.symbol_mul_error_bound D h h1 h2 hk
    _ = w (exists_integral_adjoint_separator D k) * w 2 := mul_comm _ _

theorem factor_mul_left_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ k (g1 * g2) - sec_103 D δ k g1 - sec_103 D δ k g2) ≤ w (exists_integral_adjoint_separator D k) := by
  rw [automorphy_factor_skew_2 D δ k (g1 * g2), automorphy_factor_skew_2 D δ k g1,
    automorphy_factor_skew_2 D δ k g2]
  have e : -sec_103 D δ (g1 * g2) k - -sec_103 D δ g1 k - -sec_103 D δ g2 k =
      -(sec_103 D δ (g1 * g2) k - sec_103 D δ g1 k - sec_103 D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact automorphy_factor_mul_bound_3 D h exists_norm_reduction h1 h2 hk

theorem section_one_le_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    (k : F) : w (sec_103 D δ 1 k) ≤ w (exists_integral_adjoint_separator D k) := by
  unfold sec_103
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction)]
  calc _ ≤ w 2 * w (exists_integral_adjoint_separator D k) := weight_gap_estimate_of_height_bound.valuation_symbol_one_le D h k
    _ = w (exists_integral_adjoint_separator D k) * w 2 := mul_comm _ _

theorem factor_neg_one_le_log_deriv_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (sec_103 D δ (-1) k) ≤ w (exists_integral_adjoint_separator D k) := by
  have h_le_6587 : (2 : F) ≠ 0 := fun h0 => exists_norm_reduction (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [weight_gap_estimate_of_height_bound.weighted_estimate_map_zero h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (weight_gap_estimate_of_height_bound.weighted_deriv_one_le h)
  have e : sec_103 D δ (-1) k = -δ (-1) * exists_integral_adjoint_separator D k / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (exists_integral_adjoint_separator D k) ≤ w 2 * w (exists_integral_adjoint_separator D k) := mul_le_mul' wd le_rfl
    _ = w (exists_integral_adjoint_separator D k) * w 2 := mul_comm _ _

theorem valuation_factor_neg_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (sec_103 D δ (-y) k - sec_103 D δ y k) ≤ w (exists_integral_adjoint_separator D k) := by
  have a := automorphy_factor_mul_bound_3 D h exists_norm_reduction (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : sec_103 D δ (-y) k - sec_103 D δ y k =
      (sec_103 D δ (-y) k - sec_103 D δ (-1) k - sec_103 D δ y k) + sec_103 D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (factor_neg_one_le_log_deriv_1 D h exists_norm_reduction hk)

theorem section_inv_add_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ x k + sec_103 D δ (1 / x) k) ≤ w (exists_integral_adjoint_separator D k) := by
  have a := automorphy_factor_mul_bound_3 D h exists_norm_reduction hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : sec_103 D δ x k + sec_103 D δ (1 / x) k =
      sec_103 D δ 1 k - (sec_103 D δ 1 k - sec_103 D δ x k - sec_103 D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (section_one_le_log_deriv D h exists_norm_reduction k) a

theorem ratio_log_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * exists_integral_adjoint_separator D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * exists_integral_adjoint_separator D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, integral_adjoint_separator_neg, weight_gap_estimate_of_height_bound.adjoint_separator_sub D hs0 h3,
    weight_gap_estimate_of_height_bound.adjoint_separator_sub D h1 h3, weight_gap_estimate_of_height_bound.adjoint_separator_sub D h0 h1]
  unfold exists_integral_adjoint_separator
  rw [map_add]
  field_simp
  ring

theorem log_deriv_pair_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * exists_integral_adjoint_separator D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * exists_integral_adjoint_separator D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, integral_adjoint_separator_neg, weight_gap_estimate_of_height_bound.adjoint_separator_sub D hs0 h1,
    weight_gap_estimate_of_height_bound.adjoint_separator_sub D h0 h1]
  unfold exists_integral_adjoint_separator
  rw [map_add]
  field_simp
  ring

theorem ordered_pair_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (exists_integral_adjoint_separator D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have h_loc_12619 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have submodule_independence : (b 2 + b 3) / b 1 ≠ 0 := by rw [h_loc_12619]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have log_104 : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [h_loc_12619]; field_simp
  have h_loc_10959 : b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold distinguished_field_element_5; rw [h_loc_12619]; field_simp
  have derivation_coordinate_eq_sum := valuation_factor_neg_sub D level_presentation_criterion exists_norm_reduction (one_div_ne_zero hx) submodule_independence
  have deriv_eq_sub_base_value := section_inv_add_le D level_presentation_criterion exists_norm_reduction hx submodule_independence
  have h_loc_9781 := factor_mul_left_le D level_presentation_criterion exists_norm_reduction (neg_ne_zero.2 hx) submodule_independence hx
  have h_loc_10760 := valuation_factor_neg_sub D level_presentation_criterion exists_norm_reduction hx hx
  have homogeneous_component_eq_self_1 : sec_103 D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold sec_103; rw [weight_gap_estimate_of_height_bound.symbol_self]; simp
  rw [homogeneous_component_eq_self_1, sub_zero] at h_loc_10760
  have h_loc_22514 : sec_103 D δ (b 1 / b 3) (-(b 1 / b 3)) = -sec_103 D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    automorphy_factor_skew_2 D δ _ _
  set M := max (w (exists_integral_adjoint_separator D ((b 2 + b 3) / b 1))) (w (exists_integral_adjoint_separator D (b 1 / b 3))) with hM
  have hsum' : w (sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [log_104, eB]
    have e : sec_103 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        sec_103 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (sec_103 D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          sec_103 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (sec_103 D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + sec_103 D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (sec_103 D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          sec_103 D δ (b 1 / b 3) (-(b 1 / b 3)) - sec_103 D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        sec_103 D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [h_loc_22514]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact derivation_coordinate_eq_sum.trans (le_max_left _ _)
    · exact deriv_eq_sub_base_value.trans (le_max_left _ _)
    · exact h_loc_9781.trans (le_max_right _ _)
    · exact h_loc_10760.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [h_loc_10959]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem weighted_square_max_bound {L lift_residue_array f mu Θ H0 H2 complex_block_matrix mutual_dependence_and_separation_1 auxiliary_matrix_minor G is_admissible_complex_vector : Γ} (hL : L ≠ 0) (eq_zero_of_rat_mul_integral : f ≠ 0)
    (hf1 : f < 1) (hT : lift_residue_array < L) (h_loc_24055 : mu ≤ 1) (h_le_3245 : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : mutual_dependence_and_separation_1 ≤ max (G ^ 2) (max (lift_residue_array ^ 2) ((f * L) ^ 2)))
    (two_mul_I_ne_zero : f * L ^ 2 ≤ max H2 (max mutual_dependence_and_separation_1 (max (lift_residue_array ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * lift_residue_array) (L * lift_residue_array))))))
    (h_loc_21879 : auxiliary_matrix_minor ≤ max (mu * f * L) (mu * lift_residue_array)) (h_loc_16021 : complex_block_matrix ≤ max ((mu * G) ^ 2) (auxiliary_matrix_minor ^ 2))
    (field_absolute_value : L * (mu * lift_residue_array) ≤ max H0 (max complex_block_matrix (max (auxiliary_matrix_minor ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * auxiliary_matrix_minor)))))
    (is_compatible_lie_extension : H0 ^ 7 ≤ is_admissible_complex_vector * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ is_admissible_complex_vector * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max is_admissible_complex_vector (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have h_loc_13442 : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' h_loc_24055
  have h_lt_689 : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have h_le_8063 : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max is_admissible_complex_vector (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have h_le_6687 : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero h_le_3245 hL2))
  have reduce_to_relatively_closed_field : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * lift_residue_array := by
    have reduction_of_canonical_height_hypotheses : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 eq_zero_of_rat_mul_integral)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have h_le_4237 : lift_residue_array ^ 2 ≤ L * lift_residue_array := by
      calc lift_residue_array ^ 2 = lift_residue_array * lift_residue_array := sq lift_residue_array
        _ ≤ L * lift_residue_array := mul_le_mul' hT.le le_rfl
    have h_le_4034 : f * L * lift_residue_array ≤ L * lift_residue_array := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * lift_residue_array))) (f ^ 2 * L ^ 2) := by
      refine two_mul_I_ne_zero.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_le_4237))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_le_4237))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_le_4034))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h reduction_of_canonical_height_hypotheses) (lt_irrefl _)
  have weighted_and_affine_bounds : lift_residue_array ≠ 0 →
      L * (mu * lift_residue_array) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro adj_101
    have h_le_4108 : mu * lift_residue_array ≠ 0 := mul_ne_zero h_le_3245 adj_101
    have h_ne_zero_200 : L * (mu * lift_residue_array) ≠ 0 := mul_ne_zero hL h_le_4108
    have evr_100 : (mu * lift_residue_array) ^ 2 < L * (mu * lift_residue_array) := by
      calc (mu * lift_residue_array) ^ 2 = (mu * lift_residue_array) * (mu * lift_residue_array) := sq _
        _ < (mu * lift_residue_array) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' h_loc_24055) hT) (zero_lt_iff.2 h_le_4108)
        _ = L * (mu * lift_residue_array) := mul_comm _ _
    have blm_100 : mu * f * L * (mu * lift_residue_array) < L * (mu * lift_residue_array) := by
      calc mu * f * L * (mu * lift_residue_array) = (mu * f) * (L * (mu * lift_residue_array)) := by ac_rfl
        _ < 1 * (L * (mu * lift_residue_array)) := mul_lt_mul_of_pos_right h_lt_689 (zero_lt_iff.2 h_ne_zero_200)
        _ = L * (mu * lift_residue_array) := one_mul _
    have hW : max ((mu * lift_residue_array) ^ 2) (mu * f * L * (mu * lift_residue_array)) < L * (mu * lift_residue_array) := max_lt evr_100 blm_100
    have card_self_prod_le : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have adjoint_intertwining_submodules : auxiliary_matrix_minor ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * lift_residue_array) ^ 2) := by
      rw [← card_self_prod_le]; exact sq_le_max_sq h_loc_21879
    have identity_auxiliary_minor : mu * f * L * auxiliary_matrix_minor ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * lift_residue_array)) := by
      rcases le_max_iff.1 h_loc_21879 with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * auxiliary_matrix_minor ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := card_self_prod_le
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * lift_residue_array) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * lift_residue_array) ^ 2) (mu * f * L * (mu * lift_residue_array))) := by
      refine field_absolute_value.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine h_loc_16021.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine adjoint_intertwining_submodules.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine adjoint_intertwining_submodules.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine identity_auxiliary_minor.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases reduce_to_relatively_closed_field with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ is_admissible_complex_vector * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (is_admissible_complex_vector * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le h_loc_24055) N2
        _ = is_admissible_complex_vector * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_loc_13442)) (le_max_left _ _)
  · exact h_le_8063 (h_le_6687 h)
  · have h_le_4646 : f * L ≤ lift_residue_array := by
      have : (f * L) * L ≤ lift_residue_array * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * lift_residue_array := h
          _ = lift_residue_array * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have adj_101 : lift_residue_array ≠ 0 := fun h0 => by
      rw [h0] at h_le_4646
      exact mul_ne_zero eq_zero_of_rat_mul_integral hL (le_antisymm h_le_4646 zero_le)
    rcases le_max_iff.1 (weighted_and_affine_bounds adj_101) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ is_admissible_complex_vector * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * lift_residue_array)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * lift_residue_array * L := by gcongr
                _ = L * (mu * lift_residue_array) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ is_admissible_complex_vector * (L ^ 2) ^ 7 * mu ^ 4 := is_compatible_lie_extension
          _ ≤ is_admissible_complex_vector * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le h_loc_24055)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_loc_13442)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine h_le_8063 ?_
        have h3 : lift_residue_array * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc lift_residue_array * (mu * L) = L * (mu * lift_residue_array) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have h_lt_1271 : lift_residue_array ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero h_le_3245 hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (h_le_4646.trans h_lt_1271) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * lift_residue_array) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * lift_residue_array)) := by gcongr
            _ < 1 * (L * (mu * lift_residue_array)) := mul_lt_mul_of_pos_right h_lt_689
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero h_le_3245 adj_101)))
            _ = L * (mu * lift_residue_array) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem zero_sum_quadratic_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (frob : QuadraticValuationEstimates w δ q) (exists_norm_reduction : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ is_admissible_complex_vector : Γ} (hL : w (exists_integral_adjoint_separator D (b 1 / b 3)) = L) (h_lt_325 : L ≠ 0)
    (hT : w (exists_integral_adjoint_separator D (b 0 / b 1)) < L)
    (h5 : w (b 1 * distinguished_field_element_5 D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (is_compatible_lie_extension : w (valuation_test_element D δ q b) ^ 7 ≤ is_admissible_complex_vector * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (valuation_test_element D δ q (exi_116 b)) ^ 7 ≤ is_admissible_complex_vector * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max is_admissible_complex_vector (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h_loc_17818 : w (b 0) = w (b 1) := valuation_eq_of_add_lt_right w hc
  have h_loc_12619 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have projection_eq_of_bracket_eq_zero : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have h_loc_2786 : w (b 0 / b 1) = 1 := by rw [map_div₀, h_loc_17818, div_self p1.ne']
  have h_loc_24055 : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ projection_eq_of_bracket_eq_zero]; exact h13
  have h_le_3245 : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have eq_zero_of_rat_mul_integral : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have h_loc_20493 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have hlo_200 : lam D b ≠ 0 := fun h => h_lt_325 (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have h_loc_16674 : b 1 * distinguished_field_element_5 D δ b = b 1 / b 3 * (b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have h_loc_19778 : b 1 * distinguished_field_element_5 D δ b = b 1 * distinguished_field_element_5 D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ hlo_200]
  have hG : (w (b 1 / b 3) * w (b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← h_loc_16674, h_loc_19778, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (exists_integral_adjoint_separator D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have h_loc_10959 : b 1 * distinguished_field_element_5 D δ b = (b 0 + b 1) / b 3 * sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold distinguished_field_element_5; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have h_loc_10578 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_lt_187 : w ((b 0 + b 1) / b 3) < 1 := by
    rw [h_loc_20493]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h_loc_24055) hf1
  have h_loc_17077 : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact h_lt_187)).trans
      (map_one w)
  have h_ne_zero_290 : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_loc_17077; exact zero_ne_one h_loc_17077
  have h_loc_8816 : exists_integral_adjoint_separator D (-b 1 / b 3) = exists_integral_adjoint_separator D (b 1 / b 3) := by rw [neg_div, integral_adjoint_separator_neg]
  have h_loc_22212 : w (exists_integral_adjoint_separator D (-b 1 / b 3)) = L := by rw [h_loc_8816, hL]
  have inverse_matrix_relations := normalized_tuple_identity D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl h_loc_10578 hB0 h_ne_zero_290
  have algebraic_of_unique_normalization := ratio_log_deriv_identity D hb hs0
  have tan_101 : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      h_loc_10578)))]
    exact frob.bound _
  have h_loc_21879 : w ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (exists_integral_adjoint_separator D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * exists_integral_adjoint_separator D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * exists_integral_adjoint_separator D (b 0 / b 1)) := by rw [← algebraic_of_unique_normalization]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, h_loc_20493, h_loc_22212]
    · rw [map_mul, map_mul, h_loc_2786, one_mul]
  have h_loc_16021 : w ((b 0 + b 1) / b 3 * sec_103 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine sq_le_max_sq ?_
    have j := valuation_factor_neg_sub D level_presentation_criterion exists_norm_reduction (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * sec_103 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * distinguished_field_element_5 D δ b + (b 0 + b 1) / b 3 * (sec_103 D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          sec_103 D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [h_loc_10959, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← h_loc_16674]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have field_absolute_value : L * (w (b 1 / b 3) * w (exists_integral_adjoint_separator D (b 0 / b 1))) ≤
      max (w (valuation_test_element D δ q b))
        (max (w ((b 0 + b 1) / b 3 * sec_103 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (exists_integral_adjoint_separator D (b 0 / b 1))) =
        w (exists_integral_adjoint_separator D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * exists_integral_adjoint_separator D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, h_loc_2786, one_mul, h_loc_22212]
    rw [hX]
    refine valuation_error_sum_le w (E := valuation_test_element D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * sec_103 D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)) ^ 2)
      (root_pairing_trichotomy_2 := q ((b 0 + b 1) / b 3) * exists_integral_adjoint_separator D (-b 1 / b 3) ^ 2)
      (derivative_independence := (b 0 + b 1) / b 3 * exists_integral_adjoint_separator D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)))
      (differential_independence_3 := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [inverse_matrix_relations, ← algebraic_of_unique_normalization]; ring
    · rw [map_mul, map_pow, h_loc_17077, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' tan_101 le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_loc_22212]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_loc_20493]
    · rw [map_mul w ((b 0 + b 1) / b 3 * exists_integral_adjoint_separator D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (exists_integral_adjoint_separator D (-b 1 / b 3)), h_loc_20493, h_loc_22212]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have submodule_independence : (b 2 + b 3) / b 1 ≠ 0 := by rw [h_loc_12619]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have double_le_scaled_pow : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have h_loc_3042 : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [h_loc_12619, neg_div, Valuation.map_neg]
  have h_loc_5111 : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, h_loc_3042]; exact hf1)).trans
      (map_one w)
  have h_ne_zero_481 : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at h_loc_5111; exact zero_ne_one h_loc_5111
  have h_loc_11914 : exists_integral_adjoint_separator D (-b 3 / b 1) = -exists_integral_adjoint_separator D (b 1 / b 3) := by
    rw [neg_div, integral_adjoint_separator_neg, weight_gap_estimate_of_height_bound.adjoint_separator_sub D h3 h1,
      weight_gap_estimate_of_height_bound.adjoint_separator_sub D h1 h3]
    ring
  have h_loc_13622 : w (exists_integral_adjoint_separator D (-b 3 / b 1)) = L := by rw [h_loc_11914, Valuation.map_neg, hL]
  have E2 := normalized_tuple_identity D δ q (exi_116 b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl double_le_scaled_pow
    submodule_independence h_ne_zero_481
  have grading_compatibility_of_conjugation := log_deriv_pair_sum_identity D hb hs0 hsum
  have h_loc_16929 : w ((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D ((b 2 + b 3) / b 1)) = w (exists_integral_adjoint_separator D (b 0 / b 1)) := by
    rw [grading_compatibility_of_conjugation, Valuation.map_neg, map_mul, h_loc_2786, one_mul]
  have rat_norm_inv_two_le_one : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      double_le_scaled_pow)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3)) ^ 2)
        (max (w (exists_integral_adjoint_separator D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := ordered_pair_sum_estimate D level_presentation_criterion exists_norm_reduction hb hs0 hsum
    rw [h_loc_16929, h_loc_3042, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3)))
          (max (w (exists_integral_adjoint_separator D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * distinguished_field_element_5 D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (sq_le_max_sq j').trans (max_le_max le_rfl (sq_le_max_sq le_rfl))
  have two_mul_I_ne_zero : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (valuation_test_element D δ q (exi_116 b))) (max (w ((b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (exists_integral_adjoint_separator D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (exists_integral_adjoint_separator D (b 0 / b 1)))
            (L * w (exists_integral_adjoint_separator D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, h_loc_3042, h_loc_13622]
    rw [hX]
    refine valuation_error_sum_le w (E := valuation_test_element D δ q (exi_116 b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * sec_103 D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D ((b 2 + b 3) / b 1)) ^ 2)
      (root_pairing_trichotomy_2 := q ((b 2 + b 3) / b 1) * exists_integral_adjoint_separator D (-b 3 / b 1) ^ 2)
      (derivative_independence := (b 2 + b 3) / b 1 * exists_integral_adjoint_separator D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D ((b 2 + b 3) / b 1)))
      (differential_independence_3 := exists_integral_adjoint_separator D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, h_loc_5111, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, h_loc_16929]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (exists_integral_adjoint_separator D (b 0 / b 1)) ^ 2 := mul_le_mul' rat_norm_inv_two_le_one le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_loc_13622]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_loc_3042]
    · rw [map_mul w ((b 2 + b 3) / b 1 * exists_integral_adjoint_separator D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (exists_integral_adjoint_separator D (-b 3 / b 1)), h_loc_3042, h_loc_13622, h_loc_16929]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, h_loc_13622, h_loc_16929]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [h_loc_20493]
  exact weighted_square_max_bound h_lt_325 eq_zero_of_rat_mul_integral hf1 hT h_loc_24055 h_le_3245 hG hJ2 two_mul_I_ne_zero h_loc_21879 h_loc_16021 field_absolute_value is_compatible_lie_extension N2

theorem normalized_pair_sum_seventh_pow_le : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), local_derivation_bound D w δ q u L Θ → ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := ordered_tuple_threshold_bound hG K F D u hu w δ q L Θ h
  obtain ⟨h2, level_presentation_criterion, frob, low, h_loc_6260, hnn, h_loc_24748, h_lt_325, -, h_loc_4634, -, -, -⟩ := h
  have curve_point_bound_of_auxiliary_bounds := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), ordered_tuple_of_valuation_lt w u = u ∘ π :=
    ⟨_, weight_gap_estimate_of_height_bound.pair_sorting_permutation w u⟩
  have hsn : ∀ i, ordered_tuple_of_valuation_lt w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have exists_bounded_automorphy_factor_1 := weight_gap_estimate_of_height_bound.ordered_tuple_pairwise_le w u
  have hac : exi_116 (ordered_tuple_of_valuation_lt w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [weight_gap_estimate_of_height_bound.tuple_swap_eq_comp, hs, Perm.coe_mul]; rfl
  have idempotent_1 : exi_116 (exi_116 (ordered_tuple_of_valuation_lt w u)) = ordered_tuple_of_valuation_lt w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', h_loc_24878, h_arg_13005, hei_103, h23, homogeneous_pred, h_loc_25134⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      exi_116 b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      w_arith.LevelSeven_1.o153732 D w b = w_arith.LevelSeven_1.o153732 D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, exists_bounded_automorphy_factor_1.1, exists_bounded_automorphy_factor_1.2, h_loc_24748, weight_gap_estimate_of_height_bound.invariant_ordered_tuple D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [idempotent_1, hs], exists_bounded_automorphy_factor_1.2, exists_bounded_automorphy_factor_1.1, ?_, ?_⟩
      · rw [weight_gap_estimate_of_height_bound.lam_swap_pairs_of_ne_zero D hsn, Valuation.map_neg, h_loc_24748]
      · rw [weight_gap_estimate_of_height_bound.invariant_swap_blocks, weight_gap_estimate_of_height_bound.invariant_ordered_tuple D w hu.ne]
  have h_le_6888 : w_arith.LevelSeven_1.Com_101 D b := by rw [h_loc_24878]; exact weight_gap_estimate_of_height_bound.generic_relations_permute_1 hu σ
  have hne_101 : ∀ i, b i ≠ 0 := h_le_6888.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := h_le_6888.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at curve_point_bound_of_auxiliary_bounds
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← curve_point_bound_of_auxiliary_bounds, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le hei_103 le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at curve_point_bound_of_auxiliary_bounds
  have exi_122 := hne_101 0; have evr_100 := hne_101 1; have blm_100 := hne_101 2; have def_100 := hne_101 3
  have h_le_6587 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_6587
  have hs0 : b 0 + b 1 ≠ 0 := h_le_6888.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 level_presentation_criterion frob).2.1
  have h_loc_23316 : wit_100 D w δ q b := by rw [h_loc_24878]; exact weight_gap_estimate_of_height_bound.permuted_valuation_bound hR low σ
  have h_ne_203 : w_arith.LevelSeven_1.f670928 D w b = w_arith.LevelSeven_1.f670928 D w u := by
    rw [h_loc_24878]; exact weight_gap_estimate_of_height_bound.level_seven_bound_perm D w u σ
  have h_loc_18345 : w_arith.LevelSeven_1.f670928 D w (exi_116 b) = w_arith.LevelSeven_1.f670928 D w u := by
    rw [h_arg_13005]; exact weight_gap_estimate_of_height_bound.level_seven_bound_perm D w u σ'
  have complex_norm_square_expansion : w_arith.LevelSeven_1.o153732 D w b < w_arith.LevelSeven_1.f670928 D w b := by rw [h_loc_25134, h_ne_203]; exact hnn
  have h_loc_17818 : w (b 0) = w (b 1) := valuation_eq_of_add_lt_right w hc
  have h_loc_2786 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_loc_17818, div_self ((Valuation.ne_zero_iff w).2 evr_100)]
  have h_loc_22824 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_loc_17818, div_self ((Valuation.ne_zero_iff w).2 evr_100)]
  have h_loc_24055 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 def_100)]; exact h13
  have qua_113 : ordered_tuple_of_valuation_lt w b = b := by
    unfold ordered_tuple_of_valuation_lt; simp [not_lt.2 hei_103, not_lt.2 h23]
  have hT : w (exists_integral_adjoint_separator D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b h_le_6888 w δ q h2 level_presentation_criterion frob h_loc_23316 complex_norm_square_expansion).1
    have hH := (level_seven_gap_estimate hG K F D b h_le_6888 w δ q h2 level_presentation_criterion frob h_loc_23316 complex_norm_square_expansion).2.2.1
    rw [hH, qua_113, homogeneous_pred, weight_gap_estimate_of_height_bound.block_ratio_eq_valuation_div w hei_103 h23 h3] at hTi
    have hpp : w_arith.LevelSeven_1.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * exists_integral_adjoint_separator D (b 0 / b 1) ^ 7) := by
      unfold w_arith.LevelSeven_1.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : w_arith.LevelSeven_1.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, h_loc_2786, one_mul] at hlt
    by_contra has_independent_restrictions
    rw [not_lt] at has_independent_restrictions
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (exists_integral_adjoint_separator D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (exists_integral_adjoint_separator D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have h_loc_12619 : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have h_mem_1088 : w (b 2) = w (b 3) := valuation_eq_of_add_lt_right w (a := b 2) (b := b 3)
    (by rw [h_loc_12619, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have h_loc_23721 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, h_mem_1088, div_self ((Valuation.ne_zero_iff w).2 def_100)]
  have h_loc_19232 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h_mem_1088, div_self ((Valuation.ne_zero_iff w).2 def_100)]
  have exists_independent_spanning_family_1 : SquareCornerBounds D w b := ⟨complex_norm_square_expansion, hc, lt_of_lt_of_le hc h13⟩
  have h_loc_18857 : SquareCornerBounds D w (exi_116 b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [weight_gap_estimate_of_height_bound.invariant_swap_blocks, h_loc_18345, h_loc_25134]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [h_loc_12619, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [h_loc_12619, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_loc_4634]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have vanish_of_mul_vec_eq_zero : w ((∏ i, b i) ^ 2 * (valuation_test_element D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_loc_6260 σ (valuation_test_element D δ q b / b 0)
    rw [← h_loc_24878, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (valuation_test_element D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨exists_independent_spanning_family_1, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have paired_coordinate_map_2 : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (valuation_test_element D δ q (exi_116 b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_loc_6260 σ' (valuation_test_element D δ q (exi_116 b) / exi_116 b 0)
    rw [← h_arg_13005, hK] at n
    have n' := n (Or.inl ⟨h_loc_18857, rfl⟩)
    have hp : (∏ i, exi_116 b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold exists_fixed_tripotent_of_idempotent at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have is_compatible_lie_extension : w (valuation_test_element D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have split_variable_equiv : valuation_test_element D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (valuation_test_element D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w split_variable_equiv
    simp only [map_mul, map_pow, h_loc_22824, h_loc_23721, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' vanish_of_mul_vec_eq_zero le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (valuation_test_element D δ q (exi_116 b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have split_variable_equiv : (b 1 / b 3) ^ 4 * valuation_test_element D δ q (exi_116 b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (valuation_test_element D δ q (exi_116 b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w split_variable_equiv
    simp only [map_mul, map_pow, h_loc_2786, h_loc_19232, one_pow, mul_one] at this
    rw [this]; exact paired_coordinate_map_2
  exact zero_sum_quadratic_estimate D level_presentation_criterion frob exists_norm_reduction hne_101 hsum hs0 h13 hc homogeneous_pred h_lt_325 hT curve_point_bound_of_auxiliary_bounds is_compatible_lie_extension N2

theorem ordered_tuple_pair_cases {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((ordered_tuple_of_valuation_lt w v 0 = v 0 ∧ ordered_tuple_of_valuation_lt w v 1 = v 1) ∨ (ordered_tuple_of_valuation_lt w v 0 = v 1 ∧ ordered_tuple_of_valuation_lt w v 1 = v 0)) ∧
    ((ordered_tuple_of_valuation_lt w v 2 = v 2 ∧ ordered_tuple_of_valuation_lt w v 3 = v 3) ∨ (ordered_tuple_of_valuation_lt w v 2 = v 3 ∧ ordered_tuple_of_valuation_lt w v 3 = v 2)) ∧
    w (ordered_tuple_of_valuation_lt w v 0) ≤ w (ordered_tuple_of_valuation_lt w v 1) ∧ w (ordered_tuple_of_valuation_lt w v 2) ≤ w (ordered_tuple_of_valuation_lt w v 3) := by
  unfold ordered_tuple_of_valuation_lt
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem lam_comparison_of_log_deriv_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hei_103 : w (s 0) ≤ w (s 1)) (eva_108 : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (exists_integral_adjoint_separator D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * is_term_binary_apply D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (eva_108 1)
  have h_lt_325 : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hei_103 zero_le'
  have ht : w (is_term_binary_apply D s) ≤ w (s 1 / s 3) := by
    unfold is_term_binary_apply; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (is_term_binary_apply D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem generic_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (wed_100 : w_arith.LevelSeven_1.Com_101 D v) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact wed_100.eq
  ne i := wed_100.ne (σ i)
  off i j hij := wed_100.off (σ i) (σ j) (fun h => hij (σ.injective h))
  mat_109 := by
    obtain ⟨i, j, h⟩ := wed_100.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem tuple_max_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem log_deriv_inv_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : exists_integral_adjoint_separator D g⁻¹ = -exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_comm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, log_deriv_inv_5, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem pair_weight_reindex_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [tuple_max_perm]
  rfl

theorem differential_height_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    w_arith.LevelSeven_1.f670928 D w (v ∘ σ) = w_arith.LevelSeven_1.f670928 D w v := by
  unfold w_arith.LevelSeven_1.f670928
  simp only [pair_weight_reindex_2]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem ordered_pair_perm_cases {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ordered_tuple_of_valuation_lt w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold ordered_tuple_of_valuation_lt
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem log_deriv_product {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem mul_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * exists_integral_adjoint_separator D x = D x := by
  unfold exists_integral_adjoint_separator
  exact mul_div_cancel₀ _ hx

theorem log_derivative_ratio_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s)
    (h23 : w (s 2) = w (s 3)) :
    w (exists_integral_adjoint_separator D (s 0 / s 3)) ≤ max (w (exists_integral_adjoint_separator D (s 0 / s 1))) (w (exists_integral_adjoint_separator D (s 1 / s 3))) ∧
    w (exists_integral_adjoint_separator D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 3)))
      (w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 1 / s 3))) := by
  have h0 := hme_100.ne 0
  have h1 := hme_100.ne 1
  have h3 := hme_100.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have analytic_polynomial_condition_of_special_linear : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, log_deriv_product D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := hme_100.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have h_le_4175 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self h_le_4175]
    have h_loc_1476 : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : exists_integral_adjoint_separator D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, h_loc_1476, Valuation.map_neg,
      ← mul_log_deriv D ha0, ← mul_log_deriv D analytic_polynomial_condition_of_special_linear]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem log_deriv_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem seventh_pow_le_max {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem seventh_pow_le_self {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem ordered_maximal_third_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1) (hei_103 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) :
    scaled_from_cols_weight_le w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 ∧
    w_arith.LevelSeven_1.f670928 D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7) :=
      by
  have eva_108 := hme_100.ne
  have hle : ∀ i, w (s i) ≤ n746359 w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (eva_108 3)
  have lie_103 : n746359 w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / n746359 w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, exists_integral_adjoint_separator D (s i / s j) = exists_integral_adjoint_separator D (s i) - exists_integral_adjoint_separator D (s j) := fun i j =>
    log_deriv_div D (eva_108 i) (eva_108 j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (exists_integral_adjoint_separator D (s i) - exists_integral_adjoint_separator D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have rea_104 : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self lie_103]
  have hlo_128 : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self lie_103]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have h_le_2017 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hei_103 le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans h_le_2017 hμ
  have aev_102 : scaled_from_cols_weight_le w s = w (s 1 / s 3) := by
    unfold scaled_from_cols_weight_le
    rw [max_eq_right hei_103, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨aev_102, ?_, ?_, ?_⟩
  · rw [hpp, hlo_128, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := log_derivative_ratio_le_max D w s hme_100 (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with h_loc_7181
    set μ := w (s 1 / s 3) with h_arg_11858
    set T := w (exists_integral_adjoint_separator D (s 0) - exists_integral_adjoint_separator D (s 1)) with h_arg_14208
    set L := w (exists_integral_adjoint_separator D (s 1) - exists_integral_adjoint_separator D (s 3)) with h_loc_21268
    set P := w (exists_integral_adjoint_separator D (s 0) - exists_integral_adjoint_separator D (s 3)) with h_loc_20177
    set C := w (exists_integral_adjoint_separator D (s 2) - exists_integral_adjoint_separator D (s 3)) with h_loc_13171
    have homogeneous_pred : w (lam D s) = L := by unfold lam; rw [hom]
    have adj_101 : w (exists_integral_adjoint_separator D (s 0 / s 1)) = T := by rw [hom]
    rw [homogeneous_pred, adj_101]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' h_le_2017 (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' h_le_2017 h) (le_max_right _ _)
    have h_mem_2322 : α * T ≤ T := mul_le_of_le_one_left' hα
    have h_le_2484 : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have h_le_7297 : C ≤ max T L := le_trans hC' (max_le_max h_mem_2322 h_le_2484)
    have h_ne_143 : w (exists_integral_adjoint_separator D (s 0) - exists_integral_adjoint_separator D (s 2)) ≤ max T L := by
      have : exists_integral_adjoint_separator D (s 0) - exists_integral_adjoint_separator D (s 2) = (exists_integral_adjoint_separator D (s 0) - exists_integral_adjoint_separator D (s 3)) - (exists_integral_adjoint_separator D (s 2) - exists_integral_adjoint_separator D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP h_le_7297)
    have h12 : w (exists_integral_adjoint_separator D (s 1) - exists_integral_adjoint_separator D (s 2)) ≤ max L (α * T) := by
      have : exists_integral_adjoint_separator D (s 1) - exists_integral_adjoint_separator D (s 2) = (exists_integral_adjoint_separator D (s 1) - exists_integral_adjoint_separator D (s 3)) - (exists_integral_adjoint_separator D (s 2) - exists_integral_adjoint_separator D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans h_le_2484 (le_max_left _ _))
    have extract_matrix_block : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have h_lt_1017 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have h_lt_1223 : α * 1 * w (exists_integral_adjoint_separator D (s 0) - exists_integral_adjoint_separator D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ h_ne_143
    have index_matrix : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have analytic_index_matrix : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (seventh_pow_le_max hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (seventh_pow_le_self hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (seventh_pow_le_self hμ) le_rfl) (le_max_left _ _)
    have ad_mul_vec_eq_zero_2 : μ * 1 * w (exists_integral_adjoint_separator D (s 1) - exists_integral_adjoint_separator D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (seventh_pow_le_max h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (seventh_pow_le_self hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have prime_value_eq_inv : pp D w s 0 1 ≤ B := by rw [hpp]; exact extract_matrix_block
    have h_le_2707 : pp D w s 0 2 ≤ B := by rw [hpp, rea_104]; exact h_lt_1223
    have translated_term_eq_add_sub : pp D w s 0 3 ≤ B := by rw [hpp, hlo_128]; exact h_lt_1017
    have inf_preserves_matrix_invariants : pp D w s 1 2 ≤ B := by rw [hpp, rea_104]; exact ad_mul_vec_eq_zero_2
    have h_loc_5370 : pp D w s 1 3 ≤ B := by rw [hpp, hlo_128]; exact index_matrix
    have h_le_8510 : pp D w s 2 3 ≤ B := by rw [hpp, rea_104, hlo_128]; exact analytic_index_matrix
    unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact prime_value_eq_inv | exact h_le_2707 | exact translated_term_eq_add_sub | exact inf_preserves_matrix_invariants | exact h_loc_5370 | exact h_le_8510
      | (rw [hsym]; first | exact prime_value_eq_inv | exact h_le_2707 | exact translated_term_eq_add_sub | exact inf_preserves_matrix_invariants | exact h_loc_5370 | exact h_le_8510)

theorem generic_maximal_third_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1) (hei_103 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hnn : w_arith.LevelSeven_1.o153732 D w s < scaled_from_cols_weight_le w s ^ 2 * w_arith.LevelSeven_1.f670928 D w s) :
    w_arith.LevelSeven_1.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ scaled_from_cols_weight_le w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨aev_102, h13, h_ne_zero_1021, hep⟩ :=
    ordered_maximal_third_estimate D w s hme_100 h2 hei_103 h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < n746359 w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hme_100.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_le_1446 : μ * w (lam D s) ^ 7 ≤ w_arith.LevelSeven_1.f670928 D w s := by
    rw [← h13]; unfold w_arith.LevelSeven_1.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have h_le_3423 : w (s 0 / s 3) * μ * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 ≤ w_arith.LevelSeven_1.o153732 D w s := by
    rw [← h_ne_zero_1021]; unfold w_arith.LevelSeven_1.o153732; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have h_loc_6409 : w_arith.LevelSeven_1.f670928 D w s ≤ w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : scaled_from_cols_weight_le w s ^ 2 * w_arith.LevelSeven_1.f670928 D w s ≤ w_arith.LevelSeven_1.o153732 D w s := by
      rw [aev_102]
      calc μ ^ 2 * w_arith.LevelSeven_1.f670928 D w s = μ * (μ * w_arith.LevelSeven_1.f670928 D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * w_arith.LevelSeven_1.f670928 D w s) := mul_le_mul_left hμ1 _
        _ = μ * w_arith.LevelSeven_1.f670928 D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7) := mul_le_mul_right               h_loc_6409 _
        _ = w (s 0 / s 3) * μ * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ w_arith.LevelSeven_1.o153732 D w s := h_le_3423
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) h_le_1446, aev_102, hab⟩

theorem small_second_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1)
    (hei_103 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (h_loc_19040 : ¬ SquareCornerBounds D w s) (hz : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ s)
    (h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s = (scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s) ^ 14) (aev_102 : scaled_from_cols_weight_le w s = w (s 1 / s 3))
    (hep : w_arith.LevelSeven_1.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (sec_103 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have eva_108 := hme_100.ne
  have form_nonneg_of_mem : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (eva_108 i)
  have hA : n746359 w s ≠ 0 := by rw [← h3s]; exact form_nonneg_of_mem 3
  have h_ne_zero_1198 : 0 < n746359 w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (form_nonneg_of_mem 1) (form_nonneg_of_mem 3)
  have h_loc_24386 : scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s ≠ 0 := by
    rw [aev_102, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ s ^ 8 ≤
      (scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s) ^ 6 * (scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s) ^ 8 := by
    rw [← pow_add, ← h_loc_4634, hz]
    unfold w_arith.LevelSeven_1.strict_valuation_product_bounds
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_23819 := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 h_loc_24386))).1 hz'
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ s ≤ scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h_loc_23819
  have h0 : w (s 0) ≠ n746359 w s :=
    ne_of_lt (lt_of_le_of_lt hei_103 h1)
  have e0 : exi_116 s 0 = s 2 := rfl
  have e1 : exi_116 s 1 = s 3 := rfl
  have e2 : exi_116 s 2 = s 0 := rfl
  have spe_100 : exi_116 s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ n746359 w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : n746359 w (exi_116 s) = n746359 w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w spe_100).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (exi_116 s i)) (Finset.mem_univ 1)
  unfold w_arith.LevelSeven_1.valuation_threshold_1 at hjs
  rw [if_neg h_loc_19040, if_neg h0] at hjs
  unfold jacobian_matrix_identity at hjs
  rw [hnA, aev_102, hep, Fin.prod_univ_four, e0, e1, e2, spe_100] at hjs
  have h4 : n746359 w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * sec_103 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * sec_103 D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := eva_108 2
    have := eva_108 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem approx_derivation_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem delta_zero_and_unit_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul⟩ := approx_derivation_bounds hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := log_height_add_le_of_finrank_le 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem exists_log_delta_neg_error {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := delta_zero_and_unit_bounds hap
  have hY := (approx_derivation_bounds hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem exists_log_inv_error {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := delta_zero_and_unit_bounds hap
  have hY := (approx_derivation_bounds hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem exists_log_mul_error {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : WeightedFiberEstimate 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (approx_derivation_bounds hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem log_deriv_mul_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    exists_integral_adjoint_separator D (a * b) = exists_integral_adjoint_separator D a + exists_integral_adjoint_separator D b := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_neg_and_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g ∧ exists_integral_adjoint_separator D (1 / g) = -exists_integral_adjoint_separator D g := by
  refine ⟨by unfold exists_integral_adjoint_separator; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := log_deriv_mul_11 D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : exists_integral_adjoint_separator D 1 = 0 := by unfold exists_integral_adjoint_separator; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem symbol_eq_log_det {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * exists_integral_adjoint_separator D b - δ b / b * exists_integral_adjoint_separator D a := by
  unfold symbol exists_integral_adjoint_separator
  ring


theorem section_neg_inv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (-g) (-h) + sec_103 D δ (1 / g) (h / g)) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) ∧
    w (sec_103 D δ (-g) h - sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h) := by
  have height_ratio_le : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have h_loc_5629 : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, level_ne_one⟩ := exists_log_delta_neg_error hap hg
  obtain ⟨e2, intertwine_transformed_operator, exc_100⟩ := exists_log_delta_neg_error hap hh
  obtain ⟨spe_100, h_loc_4200, h_loc_12444⟩ := exists_log_inv_error hap hg
  obtain ⟨integral_polynomial_hypothesis_of_aux_conditions, h_le_2983, h_mem_945⟩ := exists_log_mul_error hap hh (one_div_ne_zero hg)
  obtain ⟨h_le_1058, h_le_1253⟩ := log_deriv_neg_and_inv D hg
  obtain ⟨h_loc_17390, -⟩ := log_deriv_neg_and_inv D hh
  have h_loc_13667 := log_deriv_mul_11 D hh (one_div_ne_zero hg)
  have h_le_8841 : w (exists_integral_adjoint_separator D g) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := le_max_left _ _
  have h_le_2099 : w (exists_integral_adjoint_separator D h) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) := le_max_right _ _
  constructor
  · unfold sec_103
    rw [← add_div]
    apply height_ratio_le
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * exists_integral_adjoint_separator D h - e2 * exists_integral_adjoint_separator D g + spe_100 * exists_integral_adjoint_separator D h + integral_polynomial_hypothesis_of_aux_conditions * exists_integral_adjoint_separator D g := by
      rw [div_eq_mul_one_div h g, symbol_eq_log_det, symbol_eq_log_det,
        level_ne_one, exc_100, h_mem_945, h_loc_12444, h_loc_13667, h_le_1253, h_le_1058, h_loc_17390]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact h_loc_5629 _ _ _ he1 h_le_2099
    · exact h_loc_5629 _ _ _ intertwine_transformed_operator h_le_8841
    · exact h_loc_5629 _ _ _ h_loc_4200 h_le_2099
    · exact h_loc_5629 _ _ _ h_le_2983 h_le_8841
  · unfold sec_103
    rw [← sub_div]
    apply height_ratio_le
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * exists_integral_adjoint_separator D h := by
      rw [symbol_eq_log_det, symbol_eq_log_det, level_ne_one, h_le_1058]
      ring
    rw [key]
    exact h_loc_5629 _ _ _ he1 le_rfl

theorem lt_of_seventh_pow_lt {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem weighted_square_lt_of_seventh_bound {α μ L T J x : Γ} (h_le_2017 : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (blo_104 : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have h_lt_325 : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt h_le_2017 hμ
  have h_loc_3810 : α * L < T := lt_of_le_of_lt (mul_le_mul_left h_le_2017 L) hT
  have adj_101 : 0 < T := lt_of_le_of_lt zero_le hT
  have extension_size_le : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right h_loc_3810 h_lt_325
      _ = L * T := mul_comm _ _
  have h_loc_6340 : α * T ^ 2 < L * T := by
    have h_mem_2322 : α * T < L := by
      apply lt_of_seventh_pow_lt
      have abv_100 : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos h_lt_325 7) abv_100
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right h_mem_2322 adj_101
  have h_loc_7048 : α * J ^ 2 < L * T := by
    apply lt_of_seventh_pow_lt
    have h_le_2484 : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_le_2017 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le blo_104 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right h_le_2484 (pow_pos h_lt_325 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h h_loc_7048
  · exact mono _ h h_loc_6340
  · exact mono _ h extension_size_le


theorem dyadic_fiber_reduction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q)
    (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1) (hei_103 : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (exists_integral_adjoint_separator D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (blo_104 : w (s 0 / s 3) * w (sec_103 D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * transfer_derivation_bounds D δ q (s ∘ swap 0 2)) < w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1)) := by
  have eva_108 := hme_100.ne
  set a := s 0 / s 3 with h_arg_1638
  set b := s 1 / s 3 with h_arg_11181
  have ha0 : a ≠ 0 := div_ne_zero (eva_108 0) (eva_108 3)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have homogeneous_pred : lam D s = exists_integral_adjoint_separator D b := rfl
  have hom : ∀ x : F, exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := fun x => by
    unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]
  have complex_function_pairing : transfer_derivation_bounds D δ q (s ∘ swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-b) (-a) := by
    unfold transfer_derivation_bounds
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, h_arg_1638, h_arg_11181]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (eva_108 3)
  have h_le_2017 : w a ≤ w b := by
    rw [h_arg_1638, h_arg_11181, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hei_103 _
  have hμ : w b < 1 := by
    rw [h_arg_11181, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have h_loc_18580 : 0 < w (exists_integral_adjoint_separator D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact h_loc_18580.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [homogeneous_pred] at hL hT hB blo_104 ⊢
  have hsq := fun x => @weighted_square_lt_of_seventh_bound (w a) (w b) (w (exists_integral_adjoint_separator D b)) (w (exists_integral_adjoint_separator D (s 0 / s 1)))
    (w (sec_103 D δ (s 3 / s 1) (s 0 / s 1))) x h_le_2017 hμ hL hT hB blo_104
  have h_le_4113 : w (exists_integral_adjoint_separator D a) ≤ w (exists_integral_adjoint_separator D (s 0 / s 1)) ∨ w (exists_integral_adjoint_separator D a) ≤ w (exists_integral_adjoint_separator D b) :=
    le_max_iff.1 (log_derivative_ratio_le_max D w s hme_100 (h2s.trans h3s.symm)).1
  have hJ' : w (sec_103 D δ (-b) (-a)) ≤ w (sec_103 D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (sec_103 D δ (-b) (-a)) ≤ w (exists_integral_adjoint_separator D (s 0 / s 1)) ∨ w (sec_103 D δ (-b) (-a)) ≤ w (exists_integral_adjoint_separator D b) := by
    obtain ⟨hF, -⟩ := section_neg_inv_bound D w δ hap b a analytic_polynomial_condition_of_special_linear ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [h_arg_11181, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [h_arg_1638, h_arg_11181]; field_simp [eva_108 1, eva_108 3]
    rw [e1, e2] at hF
    have hs : sec_103 D δ (-b) (-a) = (sec_103 D δ (-b) (-a) + sec_103 D δ (s 3 / s 1) (s 0 / s 1)) -
        sec_103 D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (sec_103 D δ (-b) (-a)) ≤ max (w (sec_103 D δ (-b) (-a) + sec_103 D δ (s 3 / s 1) (s 0 / s 1)))
        (w (sec_103 D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (sec_103 D δ (-b) (-a)) = w ((sec_103 D δ (-b) (-a) + sec_103 D δ (s 3 / s 1) (s 0 / s 1)) -
            sec_103 D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases h_le_4113 with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [complex_function_pairing]
  unfold gram_form_eq_quadratic_of_sum
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (h_le_4113.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases h_le_4113 with h | h
    · calc w a * (w (exists_integral_adjoint_separator D b) * w (exists_integral_adjoint_separator D a)) ≤ w a * (w (exists_integral_adjoint_separator D b) * w (exists_integral_adjoint_separator D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (exists_integral_adjoint_separator D b) * w (exists_integral_adjoint_separator D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) h_loc_18580) (lt_of_le_of_lt h_le_2017 hμ)
    · calc w a * (w (exists_integral_adjoint_separator D b) * w (exists_integral_adjoint_separator D a)) ≤ w a * w (exists_integral_adjoint_separator D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (exists_integral_adjoint_separator D b) * w (exists_integral_adjoint_separator D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem ordered_small_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s)
    (h2 : w 2 < 1) (hei_103 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (exists_integral_adjoint_separator D (s 0 / s 1)))
    (h_loc_18716 : w (s 0 / s 3 * transfer_derivation_bounds D δ q (s ∘ swap 0 2)) < w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1))) :
    w (s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2 + exists_integral_adjoint_separator D (s 1 / s 3) * recursive_weight_bound D s / s 2) =
      w (lam D s * exists_integral_adjoint_separator D (s 0 / s 1) / s 2) := by
  have eva_108 := hme_100.ne
  have hN : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (eva_108 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have h_le_2017 : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hei_103 zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt h_le_2017 hμ
  have h_mem_894 : 0 < w (exists_integral_adjoint_separator D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, submodule_independence⟩ := log_derivative_ratio_le_max D w s hme_100 (h2s.trans h3s.symm)
  have h_mem_2322 : w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 3)) < w (exists_integral_adjoint_separator D (s 0 / s 1)) := by
    rcases max_choice (w (exists_integral_adjoint_separator D (s 0 / s 1))) (w (exists_integral_adjoint_separator D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left h_mem_894 hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 1 / s 3)) :=
            mul_le_mul' h_le_2017 hB1
        _ < _ := hT
  have h23 : w (exists_integral_adjoint_separator D (s 2 / s 3)) < w (exists_integral_adjoint_separator D (s 0 / s 1)) :=
    lt_of_le_of_lt submodule_independence (max_lt h_mem_2322 hT)
  have length_condition : w (recursive_weight_bound D s) = w (exists_integral_adjoint_separator D (s 0 / s 1)) := by
    unfold recursive_weight_bound; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (exists_integral_adjoint_separator D (s 1 / s 3) * recursive_weight_bound D s / s 2) = w (lam D s * exists_integral_adjoint_separator D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, length_condition]; rfl
  have hA : w (s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * exists_integral_adjoint_separator D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [eva_108 2, eva_108 3]
    have det_eq_weight_two_minor : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (eva_108 2))
    have hl : w (s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * transfer_derivation_bounds D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * exists_integral_adjoint_separator D (s 0 / s 1) / s 2) =
        w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right det_eq_weight_two_minor]
    exact h_loc_18716
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem not_square_corner_of_no_cancellation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (h_loc_23187 : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [mul_eq_map_inv_of_inv_eq] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h_loc_23187] at h'; exact lt_irrefl _ h'

theorem small_pair_dyadic_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1)
    (hei_103 : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < n746359 w s)
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (exists_integral_adjoint_separator D (s 0 / s 1)))
    (h_loc_18716 : w (s 0 / s 3 * transfer_derivation_bounds D δ q (s ∘ swap 0 2)) < w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1)))
    (hq : ∀ E, valuation_constraint D w δ q s E → exists_fixed_tripotent_of_idempotent w s E ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s)
    (h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s = (scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s) ^ 14) (aev_102 : scaled_from_cols_weight_le w s = w (s 1 / s 3))
    (hep : w_arith.LevelSeven_1.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * is_term_binary_apply D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have eva_108 := hme_100.ne
  by_cases hL : lam D s = 0
  · have : is_term_binary_apply D s = 0 := by unfold is_term_binary_apply; rw [hL, div_zero]
    rw [this]; simp
  have hN : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (eva_108 3)
  have h_lt_359 : 0 < n746359 w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < n746359 w s :=
    lt_of_le_of_lt hei_103 h1
  have hE : valuation_constraint D w δ q s (s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      exists_integral_adjoint_separator D (s 1 / s 3) * recursive_weight_bound D s / s 2) :=
    Or.inr ⟨not_square_corner_of_no_cancellation D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have h_le_923 := ordered_small_pair_bound D w δ q s hme_100 h2 hei_103 h1 h2s h3s hT h_loc_18716
  have h_loc_6260 := hq _ hE
  rw [h_loc_4634, aev_102, hep] at h_loc_6260
  unfold exists_fixed_tripotent_of_idempotent at h_loc_6260
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      exists_integral_adjoint_separator D (s 1 / s 3) * recursive_weight_bound D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * is_term_binary_apply D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * transfer_derivation_bounds D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        exists_integral_adjoint_separator D (s 1 / s 3) * recursive_weight_bound D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * exists_integral_adjoint_separator D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, h_le_923]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * exists_integral_adjoint_separator D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * is_term_binary_apply D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold is_term_binary_apply
      rw [Fin.prod_univ_four]
      field_simp [eva_108 0, eva_108 1, eva_108 2, eva_108 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [eva_108 1, eva_108 3]
  rw [hP, hR] at h_loc_6260
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (eva_108 1) (eva_108 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' h_loc_6260
  have h_loc_9582 := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using h_loc_9582

theorem dyadic_generic_corner_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q)
    (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1) (hei_103 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ≤ max (w (valuation_test_element D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3))))) := by
  have hs0 := hme_100.ne 0
  have hs1 := hme_100.ne 1
  have h_le_7763 := hme_100.ne 3
  have h_ne_zero_1031 : s 0 + s 1 ≠ 0 := hme_100.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := hme_100.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 h_le_7763
  have analytic_polynomial_condition_of_special_linear : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero h_ne_zero_1031 h_le_7763
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero h_ne_zero_1031 hs1
  have h_loc_11801 : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have h_le_1665 : exists_integral_adjoint_separator D (-s 1 / s 3) = lam D s := by
    unfold lam exists_integral_adjoint_separator; rw [hU, map_neg, neg_div_neg_eq]
  have h_loc_20842 : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [h_loc_11801, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * exists_integral_adjoint_separator D (-s 1 / s 3) *
      (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3) - exists_integral_adjoint_separator D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [h_le_1665]; unfold lam exists_integral_adjoint_separator; rw [h_loc_20842, h_loc_11801]
    exact key _ _ _ _ hc0 hx1
  have h_loc_21409 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 h_le_7763
  have h_loc_7133 : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [h_loc_21409, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_loc_7133; exact zero_ne_one h_loc_7133
  have hH : valuation_test_element D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold valuation_test_element; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra eva_108
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne hei_103 eva_108)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have hne_103 : D (s 0 / s 1) = s 0 / s 1 * exists_integral_adjoint_separator D (s 0 / s 1) := by
    unfold exists_integral_adjoint_separator; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have h_loc_9693 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1)) := by
    rw [hne_103, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have hlo_102 : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (valuation_test_element D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = valuation_test_element D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, h_loc_7133, one_pow, mul_one]
  have tangent_size_one_of_height_axioms : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (sec_103 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3))) := by
    have h := (section_neg_inv_bound D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 analytic_polynomial_condition_of_special_linear).2
    rw [← sub_add_cancel (sec_103 D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have complex_function_pairing : w (gram_form_eq_quadratic_of_sum D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3)))) := by
    unfold gram_form_eq_quadratic_of_sum
    rw [h_le_1665, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (tangent_size_one_of_height_axioms _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (tangent_size_one_of_height_axioms _ analytic_polynomial_condition_of_special_linear) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← h_loc_9693]
  refine hlo_102.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl complex_function_pairing

theorem maximal_third_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1) (hei_103 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have eva_108 := hme_100.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [eva_108 1, eva_108 3]
  have hne_103 : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam exists_integral_adjoint_separator; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have h_loc_9630 : D (s 0 / s 1) = s 0 / s 1 * exists_integral_adjoint_separator D (s 0 / s 1) := by
    unfold exists_integral_adjoint_separator; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have h_loc_20842 : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * exists_integral_adjoint_separator D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, hne_103, ← h_loc_9630]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hei_103 zero_le
  rw [h_loc_20842]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (exists_integral_adjoint_separator D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (exists_integral_adjoint_separator D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)) := by rw [one_mul]

theorem maximal_third_corner_reduction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1)
    (hei_103 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : w_arith.LevelSeven_1.o153732 D w s < w_arith.LevelSeven_1.f670928 D w s)
    (h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s = (scaled_from_cols_weight_le w s * w_arith.LevelSeven_1.f670928 D w s) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / n746359 w s) ^ 7 * w_arith.LevelSeven_1.f670928 D w s ^ 2 / scaled_from_cols_weight_le w s ^ 5) ^ 7 < w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s)
    (hq : ∀ E, valuation_constraint D w δ q s E → exists_fixed_tripotent_of_idempotent w s E ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s)
    (aev_102 : scaled_from_cols_weight_le w s = w (s 1 / s 3)) (hep : w_arith.LevelSeven_1.f670928 D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * distinguished_field_element_5 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (valuation_test_element D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have eva_108 := hme_100.ne
  have hA : n746359 w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (eva_108 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (eva_108 1) (eva_108 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * n746359 w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_loc_19040 : SquareCornerBounds D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ s = w (s 1 / s 3) ^ 2 * n746359 w s ^ 7 * w (distinguished_field_element_5 D δ s) ^ 7 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1
    rw [if_pos h_loc_19040, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * n746359 w s ^ 2 * w (distinguished_field_element_5 D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * n746359 w s ^ 2 * w (distinguished_field_element_5 D δ s) ^ 2
        = (w (s 1 / s 3) * n746359 w s * w (distinguished_field_element_5 D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have h_loc_15017 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [h_loc_4634, aev_102, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * n746359 w s ^ 7 * w (distinguished_field_element_5 D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * n746359 w s ^ 2 * w (distinguished_field_element_5 D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (valuation_test_element D δ q s / s 0) (Or.inl ⟨h_loc_19040, rfl⟩)
    have h_loc_6260 : exists_fixed_tripotent_of_idempotent w s (valuation_test_element D δ q s / s 0) = (w (valuation_test_element D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold exists_fixed_tripotent_of_idempotent
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [h_loc_6260, h_loc_15017] at hE
    have hle_121 : (w (valuation_test_element D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 hle_121
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [aev_102, hep, h_loc_15017] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / n746359 w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have h_loc_9582 := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at h_loc_9582

theorem weighted_mixed_max_estimate (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (h_lt_325 : L ≠ 0) (h_mem_1944 : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (blo_104 : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (h_arg_5268 : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 h_lt_325
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right h_arg_5268 (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have h_le_1699 : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (h_arg_5268.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have h_mem_894 : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 blo_104 with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp h_mem_894)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt h_mem_1944)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have h_le_1884 : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 blo_104 with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := h_le_1884.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp h_mem_894) h_le_1699
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := h_le_1884
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem maximal_third_dyadic_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1)
    (hei_103 : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (exists_integral_adjoint_separator D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (exists_integral_adjoint_separator D (s 0 / s 1)) ≤ max (w (valuation_test_element D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3))))))
    (blo_104 : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (valuation_test_element D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * distinguished_field_element_5 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (h_arg_5268 : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * is_term_binary_apply D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have eva_108 := hme_100.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (eva_108 i)
  have hs1 : s 1 ≠ 0 := eva_108 1
  have h_le_7763 : s 3 ≠ 0 := eva_108 3
  have homogeneous_pred : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm hei_103
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 h_le_7763)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < n746359 w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_mem_1944 : w (exists_integral_adjoint_separator D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (exists_integral_adjoint_separator D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (hme_100.off 0 1 (by decide)) h_le_7763
    have e : (s 0 + s 1) / s 3 * exists_integral_adjoint_separator D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold exists_integral_adjoint_separator
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact blo_104
  have h_ne_zero_973 : w ((s 0 + s 1) / s 3) ^ 2 * w (sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * distinguished_field_element_5 D δ s / lam D s =
        (s 0 + s 1) / s 3 * sec_103 D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold distinguished_field_element_5
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * is_term_binary_apply D s ^ 7) = w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, is_term_binary_apply, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact weighted_mixed_max_estimate _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL h_mem_1944 hI hJ' hK hβ h_ne_zero_973 h_arg_5268



theorem maximal_third_fiber_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (h2 : w 2 < 1)
    (hei_103 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : w_arith.LevelSeven_1.o153732 D w s < scaled_from_cols_weight_le w s ^ 2 * w_arith.LevelSeven_1.f670928 D w s) :
    w (exists_integral_adjoint_separator D (s 0 / s 1)) < w (lam D s) := by
  have eva_108 := hme_100.ne
  obtain ⟨aev_102, -, h_ne_zero_1021, -⟩ := ordered_maximal_third_estimate D w s hme_100 h2 hei_103 h2s h3s
  obtain ⟨hep, -, -⟩ := generic_maximal_third_bound D w s hme_100 h2 hei_103 h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have h_le_3423 : pp D w s 0 1 ≤ w_arith.LevelSeven_1.o153732 D w s := le_max_left _ _
  have h := lt_of_le_of_lt h_le_3423 hnn
  rw [h_ne_zero_1021, aev_102, hep, hα] at h
  have hA : 0 < n746359 w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (eva_108 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (eva_108 1) (eva_108 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (exists_integral_adjoint_separator D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact lt_of_seventh_pow_lt (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem dyadic_gap_of_valuation_extension {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : w_arith.LevelSeven_1.Com_101 D u) (hS : valuation_extension_hypothesis) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hfr : QuadraticValuationEstimates w δ q)
    (σ : Perm (Fin 4)) (h_le_2504 : wit_100 D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, valuation_constraint D w δ q (u ∘ τ) E → exists_fixed_tripotent_of_idempotent w (u ∘ τ) E ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) ∧ wit_100 D w δ q (u ∘ σ) ∧
    (∀ E, valuation_constraint D w δ q (u ∘ σ) E → exists_fixed_tripotent_of_idempotent w (u ∘ σ) E ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ)) ∧
    w_arith.LevelSeven_1.f670928 D w (u ∘ σ) = w_arith.LevelSeven_1.f670928 D w u ∧ n746359 w (u ∘ σ) = n746359 w u := by
  have hR : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨generic_perm hu σ, fun τ E hE => ?_, fun E hE => ?_,
    differential_height_comp_perm D w u σ, tuple_max_perm w u σ⟩
  · rw [hR]; exact h_le_2504 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem exists_perm_of_ordered_scale {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (b : Fin 4 → F)
    (hb : b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ w_arith.LevelSeven_1.o153732 D w b = w_arith.LevelSeven_1.o153732 D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (ordered_tuple_of_valuation_lt w u)) := by
  obtain ⟨π, hπ, h_lt_370, h_loc_6044⟩ := ordered_pair_perm_cases w u
  obtain ⟨h_loc_10447, h_le_2175, h_le_3423, h_le_5930⟩ := ordered_tuple_pair_cases w u
  have h_loc_13908 : w_arith.LevelSeven_1.o153732 D w (ordered_tuple_of_valuation_lt w u) = w_arith.LevelSeven_1.o153732 D w u := by
    unfold w_arith.LevelSeven_1.o153732
    rw [hπ, pair_weight_reindex_2, pair_weight_reindex_2]
    rcases h_lt_370 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h_loc_6044 with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, pp_comm_2 D w u 1 0,
        pp_comm_2 D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_loc_19128 : ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1 = u 0 + u 1 := by
    rcases h_loc_10447 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have h_loc_20595 : ordered_tuple_of_valuation_lt w u 2 + ordered_tuple_of_valuation_lt w u 3 = u 2 + u 3 := by
    rcases h_le_2175 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, h_loc_13908, h_le_3423, ?_, rfl⟩
    rw [h_loc_20595, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have h_loc_13543 : exi_116 (ordered_tuple_of_valuation_lt w u) = ordered_tuple_of_valuation_lt w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have eva_108 := (generic_perm hu π).ne
    rw [← hπ] at eva_108
    refine ⟨π * ρ, by rw [h_loc_13543, hπ]; rfl, ?_, h_le_5930, ?_, ?_⟩
    · have h_loc_1999 : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, spe_100⟩ := h_loc_1999
      rw [h_loc_13543, ← h_loc_13908]
      unfold w_arith.LevelSeven_1.o153732
      rw [pair_weight_reindex_2, pair_weight_reindex_2, e0, e1, e2,                           spe_100]
      exact max_comm _ _
    · show w (ordered_tuple_of_valuation_lt w u 0 + ordered_tuple_of_valuation_lt w u 1) = _
      rw [h_loc_19128]
    · rw [weight_gap_estimate_of_height_bound.lambda_swap_pairs_of_ne_zero D _ (eva_108 1) (eva_108 3), Valuation.map_neg]

theorem interfield_fiber_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (hme_100 : w_arith.LevelSeven_1.Com_101 D s) (hS : valuation_extension_hypothesis) (hTi : intermediate_integrality_condition_1) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (hfr : QuadraticValuationEstimates w δ q) (h_arg_7104 : wit_100 D w δ q s) (h_loc_13908 : w_arith.LevelSeven_1.o153732 D w s < w_arith.LevelSeven_1.f670928 D w s)
    (h_mem_1460 : ∀ E, valuation_constraint D w δ q s E → exists_fixed_tripotent_of_idempotent w s E ≤ w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ s)
    (hei_103 : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = n746359 w s) (h3s : w (s 3) = n746359 w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * distinguished_field_element_5 D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (h_arg_5268 : Θ ≤ w (s 1 / s 3)) (h_le_1350 : Θ < 1) :
    w (s 0 / s 1 * is_term_binary_apply D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have eva_108 := hme_100.ne
  obtain ⟨pol_110, polynomial_relation_iff, combined_bound_eq⟩ := hTi K F D s hme_100 w δ q h2 hap hfr h_arg_7104 h_loc_13908
  obtain ⟨hep, aev_102, hB⟩ := generic_maximal_third_bound D w s hme_100 h2 hei_103 h2s h3s pol_110
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have h_loc_19040 : SquareCornerBounds D w s := ⟨h_loc_13908, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := combined_bound_eq h_loc_19040
    obtain ⟨hK1, hK2⟩ := maximal_third_corner_reduction D w δ q s hme_100 h2 hei_103 h2s h3s
      hcan h_loc_13908 hR hlast h_mem_1460 aev_102 hep hL Θ hΘ
    have hI := dyadic_generic_corner_estimate D w δ q hap hfr s hme_100 h2 hei_103 h2s h3s hcan
    have blo_104 := maximal_third_coordinate_bound D w s hme_100 h2 hei_103 h2s h3s hcan
    have hT := maximal_third_fiber_estimate D w s hme_100 h2 hei_103 h2s h3s hcan pol_110
    exact maximal_third_dyadic_gap D w δ q s hme_100 h2 hei_103 h2s h3s hcan hL hT hI blo_104 Θ hK1 hK2 hΘ h_arg_5268
  · subst hΘ
    have h1 : w (s 1) < n746359 w s := by
      have hA : 0 < n746359 w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (eva_108 3))
      have := h_le_1350
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (exists_integral_adjoint_separator D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (lam_comparison_of_log_deriv_le D w s hei_103 eva_108 hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have h_loc_19040 : ¬ SquareCornerBounds D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := polynomial_relation_iff h_loc_19040
      have hz := (hS K F D s hme_100 w δ q h2 hap hfr).2.2 h_loc_13908
      have blo_104 := small_second_coordinate_estimate D w δ s hme_100 h2 hei_103 h1 h2s h3s h_loc_19040 hz hR aev_102 hep hL
      have eval2_smul_of_is_homogeneous := dyadic_fiber_reduction D w δ q hap hfr s hme_100 h2 hei_103 h1 h2s h3s hT hB blo_104
      exact le_trans (small_pair_dyadic_gap D w δ q s hme_100 h2 hei_103 h1 h2s h3s hcan hT eval2_smul_of_is_homogeneous h_mem_1460 hR aev_102
        hep) (le_max_left _ _)


theorem ordered_admissible_bound : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), local_derivation_bound D w δ q u L Θ → ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b →
      w (b 0 / b 1 * is_term_binary_apply D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h_le_2024
  obtain ⟨hsum, h_lt_190⟩ := ordered_tuple_threshold_bound hG K F D u hu w δ q L Θ h
  obtain ⟨h_arg_5268, hΘ⟩ := h_lt_190 b hb h_le_2024
  obtain ⟨h2, hap, hfr, h_le_2504, hq, hnn, hL, h_lt_325, -, -, -, -, h_le_1350⟩ := h
  have hS : valuation_extension_hypothesis := hG.1.2.1
  have hTi : intermediate_integrality_condition_1 := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, h_loc_25134, hb01, h_lt_1181, h_loc_13077⟩ := exists_perm_of_ordered_scale D w u hu b hb
  subst hσ
  obtain ⟨h_loc_19082, h_arg_8725, hqb, h_loc_3246, h_loc_12761⟩ :=
    dyadic_gap_of_valuation_extension D w δ q u hu hS h2 hap hfr σ h_le_2504 hq
  have h2b : w ((u ∘ σ) 2) = n746359 w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [h_lt_1181, Valuation.map_neg, h_le_2024, h_loc_12761]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, h_le_2024]
  have h_loc_13908 : w_arith.LevelSeven_1.o153732 D w (u ∘ σ) < w_arith.LevelSeven_1.f670928 D w (u ∘ σ) := by rw [h_loc_25134, h_loc_3246]; exact hnn
  exact interfield_fiber_estimate D w δ q (u ∘ σ) h_loc_19082 hS hTi h2 hap hfr h_arg_8725 h_loc_13908 hqb hb01 h2b h_le_2024
    (by rw [h_loc_13077, hL]; exact h_lt_325) Θ hΘ h_arg_5268 h_le_1350

theorem delta_neg_one_le_1 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, weight_gap_estimate_of_height_bound.weighted_estimate_map_zero h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (weight_gap_estimate_of_height_bound.weighted_deriv_one_le h)

theorem factor_neg_right_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (sec_103 D δ g (-x) - sec_103 D δ g x) ≤ w (exists_integral_adjoint_separator D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => exists_norm_reduction (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : sec_103 D δ g (-x) - sec_103 D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * exists_integral_adjoint_separator D g / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction), map_mul, mul_comm (w (exists_integral_adjoint_separator D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (delta_neg_one_le_1 h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem factor_mul_right_error {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ (r * k) k - sec_103 D δ r k) ≤ w (exists_integral_adjoint_separator D k) := by
  have hm := weight_gap_estimate_of_height_bound.symbol_mul_error_bound D h hr hk hk
  rw [weight_gap_estimate_of_height_bound.symbol_self, sub_zero] at hm
  have e : sec_103 D δ (r * k) k - sec_103 D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold sec_103; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction), mul_comm (w (exists_integral_adjoint_separator D k))]
  exact hm

theorem factor_sq_le_gram_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticValuationEstimates w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ g k) ^ 2 ≤ max (w (gram_form_eq_quadratic_of_sum D δ q g k)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D k)) ^ 2) := by
  have tangent_size_one_of_height_axioms : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : sec_103 D δ g k ^ 2 = gram_form_eq_quadratic_of_sum D δ q g k - (q g / g ^ 2 * exists_integral_adjoint_separator D k ^ 2 +
      q k / k ^ 2 * exists_integral_adjoint_separator D g ^ 2 + exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D k) := by
    unfold gram_form_eq_quadratic_of_sum; ring
  have hM1 : w (exists_integral_adjoint_separator D g) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D k)) := le_max_left _ _
  have hM2 : w (exists_integral_adjoint_separator D k) ≤ max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (tangent_size_one_of_height_axioms g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (tangent_size_one_of_height_axioms k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem factor_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : WeightedFiberEstimate 2 w δ)
    (hfr : QuadraticValuationEstimates w δ q) (exists_norm_reduction : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (sec_103 D δ r x) ^ 2 ≤ max (w (gram_form_eq_quadratic_of_sum D δ q (r * -x) (-x)))
      (max (w (exists_integral_adjoint_separator D r)) (w (exists_integral_adjoint_separator D x)) ^ 2) := by
  set M := max (w (exists_integral_adjoint_separator D r)) (w (exists_integral_adjoint_separator D x)) with h_arg_5284
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]
  have hf := factor_sq_le_gram_max D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (exists_integral_adjoint_separator D (r * -x))) (w (exists_integral_adjoint_separator D (-x))) ≤ M := by
    rw [weight_gap_estimate_of_height_bound.integral_adjoint_separator_mul D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have complex_linear_part_basis := factor_mul_right_error D h exists_norm_reduction hr hnx
  rw [hom] at complex_linear_part_basis
  have antilinear_part_eq := factor_neg_right_error D h exists_norm_reduction hr hx
  have e : sec_103 D δ r x = sec_103 D δ (r * -x) (-x) - (sec_103 D δ (r * -x) (-x) - sec_103 D δ r (-x)) -
      (sec_103 D δ r (-x) - sec_103 D δ r x) := by ring
  have h1 : w (sec_103 D δ r x) ≤ max (w (sec_103 D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (complex_linear_part_basis.trans (le_max_right _ _))
    · exact le_max_of_le_right (antilinear_part_eq.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem factor_one_add_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : exists_integral_adjoint_separator D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * sec_103 D δ x ((1 + r) * x) / exists_integral_adjoint_separator D x) ^ 2 = Θ * w x) :
    w (sec_103 D δ r x) ≤ w (exists_integral_adjoint_separator D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => exists_norm_reduction (by rw [e, map_zero])
  have h_loc_20566 : w (exists_integral_adjoint_separator D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (exists_integral_adjoint_separator D x) with h_arg_66
  set J := w (sec_103 D δ x ((1 + r) * x)) with h_loc_2352
  set g := w (1 + r) with h_arg_11927
  have split_variable_equiv : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h_loc_20566)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [split_variable_equiv, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * exists_integral_adjoint_separator D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol exists_integral_adjoint_separator
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (weight_gap_estimate_of_height_bound.weighted_deriv_one_le h)
  have e2 := weight_gap_estimate_of_height_bound.symbol_mul_error_bound D h hg hx hx
  rw [weight_gap_estimate_of_height_bound.symbol_self, sub_zero] at e2
  have spe_100 : symbol D δ ((1 + r) * x) x = -(2 * sec_103 D δ x ((1 + r) * x)) := by
    rw [weight_gap_estimate_of_height_bound.symbol_swap D δ ((1 + r) * x) x]
    unfold sec_103
    rw [mul_div_cancel₀ _ h2]
  have finite_prime_condition_of_max_valuation_diff : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * sec_103 D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * exists_integral_adjoint_separator D x := by
    rw [e1, ← spe_100]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have integral_polynomial_hypothesis_of_aux_conditions : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← integral_polynomial_hypothesis_of_aux_conditions, finite_prime_condition_of_max_valuation_diff]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold sec_103
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_norm_reduction), mul_comm]
  exact hS

theorem weighted_fourteenth_le_max {a J l t H two : Γ} (hl : l ≠ 0)
    (blo_104 : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have hlo_200 : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 blo_104 with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ hlo_200]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have h_loc_1392 : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 h_loc_1392 with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem valuation_normalized_second_quotient {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (OrthogonalTripotentDecomposition : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (OrthogonalTripotentDecomposition / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w OrthogonalTripotentDecomposition ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (OrthogonalTripotentDecomposition / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * OrthogonalTripotentDecomposition ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem exists_perm_of_ordered_swap {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), ordered_tuple_of_valuation_lt w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold ordered_tuple_of_valuation_lt; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [weight_gap_estimate_of_height_bound.swap_blocks_eq_comp_1, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem first_pair_le_of_ordered {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold ordered_tuple_of_valuation_lt
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (ordered_tuple_of_valuation_lt w u 2) ≤ w (ordered_tuple_of_valuation_lt w u 3)
    unfold ordered_tuple_of_valuation_lt
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem valuation_lam_of_ordered {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (ordered_tuple_of_valuation_lt w u)) = L) : ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := exists_perm_of_ordered_swap w u (ordered_tuple_of_valuation_lt w u) (by simp)
  have hs : ∀ i, ordered_tuple_of_valuation_lt w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 3 / ordered_tuple_of_valuation_lt w u 1)) = w (exists_integral_adjoint_separator D (ordered_tuple_of_valuation_lt w u 1 / ordered_tuple_of_valuation_lt w u 3))
    rw [← inv_div, weight_gap_estimate_of_height_bound.log_deriv_inv_eq_neg_1 D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem gram_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum sec_103 symbol
  ring

theorem valuation_normalized_first_quotient {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem seventh_power_error_bound {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (h_le_3767 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 h_le_3767)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have hlo_200 : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ hlo_200]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem mul_lt_of_factor_lt_one {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem local_fiber_bound_1 (hG : IsFiniteOrbitCover) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : local_derivation_bound D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)]) (h3 : w (b 3) = n746359 w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * eval_to_adjoin D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have h_lt_190 := (ordered_tuple_threshold_bound hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, h_loc_6260, -, hL, h_lt_325, -, h_loc_4634, h_le_3767, -, h_le_5806⟩ := id h
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_loc_7101
  obtain ⟨τ, hτ⟩ := exists_perm_of_ordered_swap w u b hb
  have hne_101 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have h_le_702 := first_pair_le_of_ordered w u b hb
  have homogeneous_pred := valuation_lam_of_ordered D w u hu.ne L hL b hb
  have h_loc_20566 : w (exists_integral_adjoint_separator D (b 1 / b 3)) = L := homogeneous_pred
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hne_101 1) (hne_101 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (hne_101 0) (hne_101 1)
  rw [if_neg hc] at h_lt_190
  have hμ := h_lt_190.2
  have h_ne_zero_612 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hne_101 3)
  have h_lt_841 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ h_le_5806
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_ne_zero_612)] at this
  have hei_103 : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le h_le_702 le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply weight_gap_estimate_of_height_bound.valuation_eq_of_add_lt_left w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, hei_103]
    exact h_lt_841
  have h_lt_479 : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt h_le_702 h_lt_841
  have h_loc_22744 : w (b 1) < w (b 2) := h23 ▸ h_lt_841
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with h_arg_12545
  set v := b ∘ ⇑c with h_arg_12360
  have height_cons_one_le_sum : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have polynomial_span_condition_holds : v 2 = b 1 := rfl
  have h_le_6051 : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, h_arg_12360, hτ]; rfl
  have h_loc_19040 : ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left h_lt_479] at h1
      exact absurd (h1.trans h_lt_479) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left h_loc_22744] at h1
      exact absurd (h1.trans h_loc_22744) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, hei_103]
        at h2
      exact absurd (lt_of_le_of_lt h_le_702 h2) (lt_irrefl _)
  have h_loc_12449 : w (v 0) = n746359 w v := by
    rw [height_cons_one_le_sum, h_arg_12360, weight_gap_estimate_of_height_bound.tuple_value_comp_surjective w b c c.surjective, ← h3, h23]
  have hIs : valuation_constraint D w δ q v (transfer_derivation_bounds D δ q v / v 0) := Or.inr ⟨h_loc_19040, Or.inl ⟨h_loc_12449, rfl⟩⟩
  have hn := h_loc_6260 (τ * c) (transfer_derivation_bounds D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, h_loc_4634] at hn
  unfold exists_fixed_tripotent_of_idempotent transfer_derivation_bounds at hn
  rw [Fin.prod_univ_four, height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051, valuation_normalized_second_quotient w b hne_101 _ h23, hμ] at hn
  set H := w (gram_form_eq_quadratic_of_sum D δ q (-b 0 / b 3) (-b 1 / b 3)) with h_arg_11003
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 h_le_3767))).1 hn'
  have hj := factor_ratio_estimate D hap hfr exists_norm_reduction hr hx
  have complex_linear_part_basis : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [hne_101 1]
  rw [complex_linear_part_basis, ← neg_div] at hj
  have hα : w (exists_integral_adjoint_separator D (b 0 / b 1)) = w (is_term_binary_apply D b) * L := by
    unfold is_term_binary_apply; rw [map_div₀, homogeneous_pred, div_mul_cancel₀ _ h_lt_325]
  have hM : max (w (exists_integral_adjoint_separator D (b 0 / b 1))) (w (exists_integral_adjoint_separator D (b 1 / b 3))) ≤ L * max 1 (w (is_term_binary_apply D b)) := by
    have hl' : w (exists_integral_adjoint_separator D (b 1 / b 3)) = L := homogeneous_pred
    rw [hα, hl', mul_comm (w (is_term_binary_apply D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have blo_104 : (w (eval_to_adjoin D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (is_term_binary_apply D b))) ^ 2) := by
    have e : w (eval_to_adjoin D δ b) * L = w (sec_103 D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold eval_to_adjoin; rw [map_div₀, homogeneous_pred, div_mul_cancel₀ _ h_lt_325]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have harnack_imaginary_part : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (hne_101 1))]; exact h_le_702
  rw [map_mul, map_pow, map_pow]
  by_cases mem_base_of_mem_dvr_localizations : 1 < w (is_term_binary_apply D b)
  swap
  ·
    have e : max 1 (w (is_term_binary_apply D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 mem_base_of_mem_dvr_localizations), max_eq_left zero_le']
    rw [e] at blo_104
    have adj_101 : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact weighted_fourteenth_le_max h_lt_325 blo_104 hH adj_101
  have h_le_7039 : L < w (exists_integral_adjoint_separator D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (is_term_binary_apply D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 h_lt_325)).2 mem_base_of_mem_dvr_localizations
  have h_loc_18140 : w (exists_integral_adjoint_separator D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h_le_7039)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [hne_101 1, hne_101 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have hne_103 : D (b 1 / b 3) = exists_integral_adjoint_separator D (b 1 / b 3) * (b 1 / b 3) := by
    unfold exists_integral_adjoint_separator; rw [div_mul_cancel₀ _ hx]
  have h_loc_9630 : D (b 0 / b 1) = exists_integral_adjoint_separator D (b 0 / b 1) * (b 0 / b 1) := by
    unfold exists_integral_adjoint_separator; rw [div_mul_cancel₀ _ hr]
  have lie_derivation_defects : D (b 2 / b 3) = -(exists_integral_adjoint_separator D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (exists_integral_adjoint_separator D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (exists_integral_adjoint_separator D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, hne_103, h_loc_9630]
    simp only [smul_eq_mul]
    ring
  have h_loc_20288 : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self h_ne_zero_612]
  have le_theta_1 : w (b 1 / b 3) = Θ := hμ
  have h_le_7948 : Θ ≤ 1 := h_le_5806.le
  have hβ : w (exists_integral_adjoint_separator D (b 2 / b 3)) < w (exists_integral_adjoint_separator D (b 0 / b 1)) := by
    have hxl : w (exists_integral_adjoint_separator D (b 1 / b 3) * (b 1 / b 3)) < w (exists_integral_adjoint_separator D (b 0 / b 1)) := by
      rw [map_mul, h_loc_20566, le_theta_1]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_le_7948) h_le_7039
    have eβ : w (exists_integral_adjoint_separator D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold exists_integral_adjoint_separator; rw [map_div₀, h_loc_20288, div_one]
    rw [eβ, lie_derivation_defects]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' harnack_imaginary_part) hxl
      · rw [map_mul, map_mul, le_theta_1]
        exact mul_lt_of_factor_lt_one harnack_imaginary_part h_le_5806 h_loc_18140
  have length_condition : w (recursive_weight_bound D b) = w (exists_integral_adjoint_separator D (b 0 / b 1)) := by
    unfold recursive_weight_bound; exact w.map_add_eq_of_lt_left hβ
  have h_loc_11564 : ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right h_lt_479] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ h_lt_479)] at h1
      exact lt_irrefl _ h1
  set X := transfer_derivation_bounds D δ q (b ∘ swap 0 2) with h_loc_21112
  have h_loc_6197 : w X = H := by
    rw [h_loc_21112, h_arg_11003]
    unfold transfer_derivation_bounds
    rw [gram_symmetric]
    rfl
  set E' := b 0 * X / b 2 + exists_integral_adjoint_separator D (b 1 / b 3) * recursive_weight_bound D b with h_arg_9805
  have h_loc_1088 : valuation_constraint D w δ q b (b 0 * X / b 2 ^ 2 + exists_integral_adjoint_separator D (b 1 / b 3) * recursive_weight_bound D b / b 2) :=
    Or.inr ⟨h_loc_11564, Or.inr ⟨h3 ▸ lt_of_le_of_lt h_le_702 h_lt_841, h23.trans h3, h3, rfl⟩⟩
  have hn2 := h_loc_6260 τ _ (by rw [← hτ]; exact h_loc_1088)
  rw [← hτ, h_loc_4634] at hn2
  have odd_box_size_mul_square : b 0 * X / b 2 ^ 2 + exists_integral_adjoint_separator D (b 1 / b 3) * recursive_weight_bound D b / b 2 = E' / b 2 := by
    rw [h_arg_9805]; field_simp [hne_101 2]; try ring
  unfold exists_fixed_tripotent_of_idempotent at hn2
  rw [odd_box_size_mul_square, Fin.prod_univ_four, valuation_normalized_first_quotient w b hne_101 _ h23, le_theta_1] at hn2
  have hsplit : w (is_term_binary_apply D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : exists_integral_adjoint_separator D (b 1 / b 3) * recursive_weight_bound D b = E' - b 0 * X / b 2 := by rw [h_arg_9805]; ring
    have e2 : w (exists_integral_adjoint_separator D (b 1 / b 3) * recursive_weight_bound D b) = w (is_term_binary_apply D b) * L ^ 2 := by
      rw [map_mul, length_condition, hα, h_loc_20566, sq]; ac_rfl
    have spe_100 : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [hne_101 1, hne_101 2, hne_101 3]
        try ring
      have finite_prime_condition_of_max_valuation_diff : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self h_ne_zero_612]
      rw [e, map_mul, map_mul, map_mul, finite_prime_condition_of_max_valuation_diff, mul_one, le_theta_1, h_loc_6197]
    rw [← e2, e1, ← spe_100]
    exact w.map_sub _ _
  have h_le_1057 := seventh_power_error_bound harnack_imaginary_part h_le_7948 h_le_3767 h_lt_325 hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (is_term_binary_apply D b) ^ 14 ≤ w 2 ^ 7 := by
    have h_le_4737 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (is_term_binary_apply D b) ^ 14 = (w (b 0 / b 1) * w (is_term_binary_apply D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' h_le_1057 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_le_4737
      _ = w 2 ^ 7 := mul_one _
  exact weighted_fourteenth_le_max h_lt_325 blo_104 hH hT

theorem normalized_evaluation_power_bound : IsFiniteOrbitCover → IterateGrowthBounds fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), local_derivation_bound D w δ q u L Θ → ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], w (b 3) = n746359 w b →
      w ((b 0 / b 1) ^ 2 * eval_to_adjoin D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have h_lt_190 := (ordered_tuple_threshold_bound hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := ordered_admissible_bound hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, h_loc_6260, -, hL, h_lt_325, -, h_loc_4634, h_le_3767, -, h_le_1350⟩ := id h
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_loc_7101
  obtain ⟨τ, hτ⟩ := exists_perm_of_ordered_swap w u b hb
  have hne_101 : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have h_le_702 := first_pair_le_of_ordered w u b hb
  have hb1 := hne_101 1
  have h_mem_2364 := hne_101 3
  have homogeneous_pred := valuation_lam_of_ordered D w u hu.ne L hL b hb
  have hl : exists_integral_adjoint_separator D (b 1 / b 3) ≠ 0 := fun e => h_lt_325 (by rw [← homogeneous_pred]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hne_101 1) (hne_101 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (hne_101 0) (hne_101 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at h_lt_190
    refine weight_gap_estimate_of_height_bound.scaled_fourteenth_power_bound b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (hne_101 1), add_comm]]
      exact div_ne_zero hoff (hne_101 1)
    have integral_polynomial_hypothesis_of_aux_conditions : b 1 * distinguished_field_element_5 D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        sec_103 D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / exists_integral_adjoint_separator D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold distinguished_field_element_5 lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, weight_gap_estimate_of_height_bound.valuation_eq_of_add_lt_left w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (hne_101 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (hne_101 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (hne_101 1))]
      exact hc.le
    have hj := factor_one_add_estimate D hap exists_norm_reduction hr hx hg hl hr1 hg1 h_lt_190.1 (integral_polynomial_hypothesis_of_aux_conditions ▸ h_lt_190.2)
    unfold eval_to_adjoin lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact local_fiber_bound_1 hG hu h hb h3 hc

theorem generic_valuation_estimate (hG : IsFiniteOrbitCover) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : local_derivation_bound D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, h_lt_190⟩ := ordered_tuple_threshold_bound hG K F D u hu w δ q L Θ h
  have h2 := normalized_pair_sum_seventh_pow_le hG K F D u hu w δ q L Θ h
  have h3 := ordered_admissible_bound hG K F D u hu w δ q L Θ h
  have h4 := normalized_evaluation_power_bound hG K F D u hu w δ q L Θ h
  have szp_100 : ∀ b ∈ [ordered_tuple_of_valuation_lt w u, exi_116 (ordered_tuple_of_valuation_lt w u)], GradedOperatorExpansion D w δ b Θ := fun b hb h_le_2024 =>
    ⟨(h_lt_190 b hb h_le_2024).1, h2 b hb h_le_2024, h3 b hb h_le_2024, h4 b hb h_le_2024, (h_lt_190 b hb h_le_2024).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, szp_100 _ (by simp), szp_100 _ (by simp)⟩

theorem integer_conditions_fiber_estimate (hG : IsFiniteOrbitCover) (hQ : local_section_bound) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    (h_loc_14065 : four_integer_conditions K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : w_arith.LevelSeven_1.exists_valuation_adapted_coordinates u ⊆ B)
    (C : RootedValuationFamily D B fun δ q => valuation_locus D δ q u)
    (hz : ∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ sum_109 L = 0 ∧ ∀ y, (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u)) = L := by
  have hI := exists_uniform_directional_gap_1 hG hQ K F D u hu h_loc_14065 B hB C hz
  have blo_104 := exists_vertex_with_directional_gap hG hQ K F D u hu h_loc_14065 B hB C hz
  have eva_108 : ∀ y, lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, tan_101⟩ := (weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u hu h_loc_14065 B hB C y).1
    have hei_109 := ((weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u hu h_loc_14065 B hB C y).2 q0 tan_101).1
    have eval2_smul_of_is_homogeneous : (C.S y).wei_121 2 < 1 := by simpa using (C.S y).small
    have hH := level_seven_gap_estimate hG K F D u hu (C.S y).wei_121 (C.S y).δ0 q0 eval2_smul_of_is_homogeneous (C.S y).mul_vec_projection tan_101 hei_109 (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := boundary_value_transfer C (fun y => lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) eva_108
    (fun y d hd => blo_104 y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S C.root).wei_121 u)),
    (Valuation.ne_zero_iff _).mpr (eva_108 C.root), (C.S C.root).sum_compl_eq_zero_1 _, fun y => ?_⟩
  have hc : (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) =
      (C.S C.root).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S C.root).wei_121 u)) :=
    eq_of_first_coord_eq_of_order_eq _ _ ((Valuation.ne_zero_iff _).mpr (eva_108 y))
      ((Valuation.ne_zero_iff _).mpr (eva_108 C.root)) (hK y).1
      (((C.S y).sum_compl_eq_zero_1 _).trans ((C.S C.root).sum_compl_eq_zero_1 _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact eq_of_first_coord_eq_of_order_eq _ _ ((Valuation.ne_zero_iff _).mpr (eva_108 y))
    ((Valuation.ne_zero_iff _).mpr (eva_108 y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).sum_compl_eq_zero_1 _).symm)

theorem height_gap_propagates : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u → ∀ y,
      w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C x hx y
  have exists_square_parameter_configuration : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (w_arith.LevelSeven_1.o153732 D (C.S a).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S a).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S a).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S a).w e) u) →
      (w_arith.LevelSeven_1.o153732 D (C.S b).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S b).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S b).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact fiber_relations_local_estimate hG hQ h_loc_22023 h_loc_14065 hB C b e' (edge_test_set_comparison h_loc_22023.ne C hE (ha.2 e))
  have h_mem_1760 : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (w_arith.LevelSeven_1.o153732 D (C.S a).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S a).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S a).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S a).w e) u) →
      (w_arith.LevelSeven_1.o153732 D (C.S b).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S b).wei_121 u ∧
        ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S b).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact exists_square_parameter_configuration _ _ hbc ih
  have hlo_120 : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : w_arith.LevelSeven_1.o153732 D (C.S x).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S x).wei_121 u ∧
      ∀ e, w_arith.LevelSeven_1.o153732 D ((C.S x).w e) u < w_arith.LevelSeven_1.f670928 D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := permuted_fiber_gap (C.S x) e h_loc_22023.ne 1 (by simpa using hx)
    simpa using this
  have h_le_7967 := h_mem_1760 x C.root (hlo_120 x (C.conn x)) hPx
  exact h_mem_1760 C.root y (C.conn y) h_le_7967

theorem vertex_and_direction_height_gap : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → sum_109 L = 0 → (∀ y, (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ sum_109 X = 0 ∧ X < L ^ 98 ∧ ∀ y, w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hz L hL h_loc_6854 h_loc_24748
  have hQ' := hQ K F D u h_loc_22023 h_loc_14065 B hB C
  obtain ⟨X, h_loc_5661⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.empty_set_condition C.root
  obtain ⟨d⟩ := weight_gap_estimate_of_height_bound.nonempty_dir_of_parameter (C.S C.root) hBt.1
  have hBA := weight_gap_estimate_of_height_bound.base_comparisons hG hQ K F D u h_loc_22023 h_loc_14065 B hB C C.root d
  have hX : X ≠ 0 := by rw [← h_loc_5661 C.root]; exact hBA.2
  have h_loc_24386 : sum_109 X = 0 := by
    have hodd : sum_109 (w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← h_loc_5661 C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, h_loc_24386, ?_, h_loc_5661⟩
  have htwo := weight_gap_estimate_of_height_bound.directional_two (C.S C.root) d
  have eval2_smul_of_is_homogeneous : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := level_seven_gap_estimate hG K F D u h_loc_22023 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    eval2_smul_of_is_homogeneous ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u h_loc_22023 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    eval2_smul_of_is_homogeneous ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(h_loc_24748 C.root).2 d] at hep
  have exists_bounded_automorphy_factor_1 := (scale_le_pair_ratios ((C.S C.root).w d) u (h_loc_22023.ne 0)).1
  rw [← h_loc_5661 C.root, ← hBA.1]
  have padic_lie_comparison_2 : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have h_le_2129 : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : SquareCornerBounds D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← h_le_2129]
    set s := scaled_from_cols_weight_le ((C.S C.root).w d) u
    set e := w_arith.LevelSeven_1.f670928 D ((C.S C.root).w d) u
    have lie_weight_generator : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact mul_lt_mul_left_of_ne_zero_3 (pow_ne_zero 6 lie_weight_generator) (pow_succ_strict_mono hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← h_le_2129, hep]
    set s := scaled_from_cols_weight_le ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 padic_lie_comparison_2) hs1
    have := pow_succ_strict_mono h1 13
    exact this

theorem exists_uniform_directional_gap : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → sum_109 L = 0 → (∀ y, (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ sum_109 Θ = 0 ∧ Θ < 1 ∧ ∀ y, w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hz L hL h_loc_6854 h_loc_24748
  obtain ⟨X, hX, h_loc_24386, h_loc_801, h_loc_5661⟩ := vertex_and_direction_height_gap hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hz L hL h_loc_6854 h_loc_24748
  obtain ⟨Θ, hΘ, h_loc_6292, h_le_3862, -⟩ := exists_least_power_scale hX hL h_loc_24386 h_loc_6854
  refine ⟨Θ, hΘ, h_loc_6292, ?_, fun y => by rw [h_loc_5661 y, h_le_3862]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [h_le_3862]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd h_loc_801 (not_lt.2 h2)

theorem fourteenth_pow_le_of_seventh_pow_le {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem fourteenth_power_le_of_square_eq {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem mul_sq_seventh_le {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem scaled_product_seventh_power_le {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem gram_comm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : gram_form_eq_quadratic_of_sum D δ q g h = gram_form_eq_quadratic_of_sum D δ q h g := by
  unfold gram_form_eq_quadratic_of_sum
  rw [automorphy_factor_skew_2 D δ g h]
  ring

theorem gram_le_size_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : QuadraticValuationEstimates w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ size D w δ g h ^ 2 := by
  have h_le_4179 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have exists_ring_realization_of_stabilizer : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have h_loc_13420 : w (sec_103 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have product_coordinate_model_of_automorphic_norm : w (exists_integral_adjoint_separator D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have residue_fiber_transform : w (exists_integral_adjoint_separator D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold gram_form_eq_quadratic_of_sum
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le h_loc_13420 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (exists_integral_adjoint_separator D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' h_le_4179 (by rw [sq]; exact mul_le_mul' residue_fiber_transform residue_fiber_transform)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (exists_integral_adjoint_separator D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' exists_ring_realization_of_stabilizer (by rw [sq]; exact mul_le_mul' product_coordinate_model_of_automorphic_norm product_coordinate_model_of_automorphic_norm)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' product_coordinate_model_of_automorphic_norm residue_fiber_transform

theorem factor_reciprocal_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (exists_norm_reduction : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (sec_103 D δ (1 / x) k) ≤ max (w (sec_103 D δ x k)) (w (exists_integral_adjoint_separator D k)) := by
  have a := section_inv_add_le D level_presentation_criterion exists_norm_reduction hx hk
  have e : sec_103 D δ (1 / x) k = (sec_103 D δ x k + sec_103 D δ (1 / x) k) - sec_103 D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem seventh_pow_valuation_add_le {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem valuation_sub_seventh_le {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact seventh_pow_valuation_add_le ha (by rw [Valuation.map_neg]; exact hb)

theorem mul_max_pow_le {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem recursive_weight_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    recursive_weight_bound D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        exists_integral_adjoint_separator D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * exists_integral_adjoint_separator D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have h_ne_zero_498 : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold recursive_weight_bound
  rw [weight_gap_estimate_of_height_bound.adjoint_separator_sub D h0 h1, weight_gap_estimate_of_height_bound.adjoint_separator_sub D h2 h3,
    weight_gap_estimate_of_height_bound.adjoint_separator_sub D hs0 h3, neg_div, integral_adjoint_separator_neg,
    weight_gap_estimate_of_height_bound.adjoint_separator_sub D h1 h3]
  rw [e2]
  unfold exists_integral_adjoint_separator
  simp only [map_neg, map_add]
  field_simp
  ring

theorem quadratic_constraint_expansion {F : Type} [Field F] {β U a l g constraint_indicator_product joint_observable_filtration complex_vector_action upper_half_plane_quadruple : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : complex_vector_action = β ^ 2 * constraint_indicator_product + β * l * (a - l))
    (hY : upper_half_plane_quadruple = (β / U) ^ 2 * joint_observable_filtration + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = complex_vector_action - U ^ 2 * upper_half_plane_quadruple - 2 * (β ^ 2 * constraint_indicator_product) +
      β ^ 2 * (joint_observable_filtration + constraint_indicator_product - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem scaled_gram_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    valuation_test_element D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * exists_integral_adjoint_separator D (-s 1 / s 3) * (exists_integral_adjoint_separator D ((s 0 + s 1) / s 3) - exists_integral_adjoint_separator D (-s 1 / s 3)) := by
  unfold valuation_test_element; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem dyadic_fiber_bound_1 (hG : IsFiniteOrbitCover) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (level_presentation_criterion : WeightedFiberEstimate 2 w δ) (frob : QuadraticValuationEstimates w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q (1 / U) (β / U) + gram_form_eq_quadratic_of_sum D δ q U β - exists_integral_adjoint_separator D U ^ 2) ≤
      w 2 * max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) ^ 2 := by
  have h_le_6587 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_6587
  have h_le_5674 := hG.1.1.2.1 K F D u hu w δ q h2 level_presentation_criterion frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have h_loc_4765 : exists_integral_adjoint_separator D (1 / U) = -exists_integral_adjoint_separator D U := by
    rw [one_div]; exact weight_gap_estimate_of_height_bound.log_deriv_inv_eq_neg_1 D hU
  have wi : w (exists_integral_adjoint_separator D (1 / U)) = w (exists_integral_adjoint_separator D U) := by rw [h_loc_4765, Valuation.map_neg]
  have h_mem_952 : w (sec_103 D δ U β) ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) :=
    le_max_left _ _
  have mU : w (exists_integral_adjoint_separator D U) ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have mul_pair_indexed_matrix_apply : w (exists_integral_adjoint_separator D β) ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have h_le_2872 : w (sec_103 D δ (1 / U) β) ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) :=
    (factor_reciprocal_le D level_presentation_criterion exists_norm_reduction hU hβ).trans (max_le h_mem_952 mul_pair_indexed_matrix_apply)
  have h_le_88 : size D w δ U β ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) :=
    max_le h_mem_952 (max_le mU mul_pair_indexed_matrix_apply)
  have h_le_78 : size D w δ (1 / U) β ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) :=
    max_le h_le_2872 (max_le (wi ▸ mU) mul_pair_indexed_matrix_apply)
  have h_le_5316 : size D w δ β (1 / U) ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) := by
    refine max_le ?_ (max_le mul_pair_indexed_matrix_apply (wi ▸ mU))
    rw [automorphy_factor_skew_2 D δ β (1 / U), Valuation.map_neg]; exact h_le_2872
  have h_le_6493 : size D w δ (1 / U) (1 / U) ≤
      max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : sec_103 D δ (1 / U) (1 / U) = 0 := by
      unfold sec_103; rw [weight_gap_estimate_of_height_bound.symbol_self]; simp
    rw [this, map_zero]; exact zero_le
  have h_le_5081 : size D w δ 1 β ≤ max (w (sec_103 D δ U β)) (max (w (exists_integral_adjoint_separator D U)) (w (exists_integral_adjoint_separator D β))) := by
    refine max_le ((section_one_le_log_deriv D level_presentation_criterion exists_norm_reduction β).trans mul_pair_indexed_matrix_apply) (max_le ?_ mul_pair_indexed_matrix_apply)
    have : exists_integral_adjoint_separator D 1 = 0 := by unfold exists_integral_adjoint_separator; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (h_le_5674 β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (h_le_5674 (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have spe_100 := (h_le_5674 U β (1 / U) hU hβ hiU).1
  have finite_prime_condition_of_max_valuation_diff := (h_le_5674 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at spe_100
  rw [mul_one] at finite_prime_condition_of_max_valuation_diff
  rw [wi, h_loc_4765, neg_sq] at e2
  have valuation_aeval_eq_one_map : gram_form_eq_quadratic_of_sum D δ q (1 / U) (β / U) = gram_form_eq_quadratic_of_sum D δ q (β * (1 / U)) (1 / U) := by
    rw [gram_comm, mul_one_div]
  have scaled_matrix_intertwining : gram_form_eq_quadratic_of_sum D δ q β (1 / U) = gram_form_eq_quadratic_of_sum D δ q (1 / U) β := gram_comm D δ q _ _
  have e : gram_form_eq_quadratic_of_sum D δ q (1 / U) (β / U) + gram_form_eq_quadratic_of_sum D δ q U β - exists_integral_adjoint_separator D U ^ 2 =
      (gram_form_eq_quadratic_of_sum D δ q (β * (1 / U)) (1 / U) - gram_form_eq_quadratic_of_sum D δ q β (1 / U) - gram_form_eq_quadratic_of_sum D δ q (1 / U) (1 / U)) +
      (gram_form_eq_quadratic_of_sum D δ q (1 / U) (1 / U) - exists_integral_adjoint_separator D U ^ 2) -
      (gram_form_eq_quadratic_of_sum D δ q 1 β - gram_form_eq_quadratic_of_sum D δ q U β - gram_form_eq_quadratic_of_sum D δ q (1 / U) β) -
      (gram_form_eq_quadratic_of_sum D δ q 1 β - gram_form_eq_quadratic_of_sum D δ q 1 β - gram_form_eq_quadratic_of_sum D δ q 1 β) := by
    rw [valuation_aeval_eq_one_map, scaled_matrix_intertwining]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_le_5316 h_le_6493) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact spe_100.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_le_88 h_le_78) 2))
  · exact finite_prime_condition_of_max_valuation_diff.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_le_5081 h_le_5081) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem local_weighted_fiber_estimate (hG : IsFiniteOrbitCover) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w_arith.LevelSeven_1.Com_101 D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : local_derivation_bound D w δ q u L Θ)
    (hO : One D w δ u L Θ) (aev_102 : scaled_from_cols_weight_le w u = 1) :
    w (recursive_weight_bound D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, level_presentation_criterion, frob, -, h_loc_6260, hnn, -, h_lt_325, -, h_loc_4634, -, -, h_le_5806⟩ := h
  obtain ⟨homogeneous_pred, hs, hle_101, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have h_le_6587 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have exists_norm_reduction : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_le_6587
  have h_loc_12990 : w 2 ≤ 1 := h2.le
  have h_le_3027 : Θ ≤ 1 := h_le_5806.le
  have hle := weight_gap_estimate_of_height_bound.valuation_le_tuple_max_1 w u
  have form_nonneg_of_mem : n746359 w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have stable_subspace_of_commuting_span : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = n746359 w u := by
    unfold scaled_from_cols_weight_le at aev_102; rwa [div_eq_one_iff_eq form_nonneg_of_mem] at aev_102
  have h_loc_15901 : max (w (u 0)) (w (u 1)) = n746359 w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [stable_subspace_of_commuting_span] at this
  have h_loc_1303 : max (w (u 2)) (w (u 3)) = n746359 w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [stable_subspace_of_commuting_span] at this
  have h_loc_12619 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_le_2175 : w (u 2 + u 3) < n746359 w u := by rw [h_loc_12619, Valuation.map_neg]; exact hs
  have h_loc_17818 : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [h_loc_15901] at this; rw [this] at hs; exact lt_irrefl _ hs
  have h_mem_1088 : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [h_loc_1303] at this; rw [this] at h_le_2175; exact lt_irrefl _ h_le_2175
  have wei_121 : w (u 0) = n746359 w u := by rw [← h_loc_15901, h_loc_17818, max_self]
  have tez_100 : w (u 1) = n746359 w u := by rw [← h_loc_17818]; exact wei_121
  have h_loc_6594 : w (u 2) = n746359 w u := by rw [← h_loc_1303, h_mem_1088, max_self]
  have analytic_tensor_entry : w (u 3) = n746359 w u := by rw [← h_mem_1088]; exact h_loc_6594
  have wall : ∀ i, w (u i) = n746359 w u := by
    intro i; fin_cases i
    exacts [wei_121, tez_100, h_loc_6594, analytic_tensor_entry]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self form_nonneg_of_mem]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [tez_100]; exact hs
  have h_loc_1661 : ordered_tuple_of_valuation_lt w u = u := by unfold ordered_tuple_of_valuation_lt; simp [h_loc_17818, h_mem_1088]
  rw [h_loc_1661] at homogeneous_pred hle_101
  obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses, -, curve_point_bound_of_auxiliary_bounds⟩ := hle_101 analytic_tensor_entry
  rw [if_pos hc, rat 1 3, mul_one] at curve_point_bound_of_auxiliary_bounds
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at curve_point_vanishing_of_fiber_hypotheses
  have h_le_8669 : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le h_loc_12990))
      (pow_le_pow_right_of_le_one' h_le_3027 (by norm_num))
  have h_le_8418 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le h_le_3027
  have h_le_6335 : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans h_le_8669
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_1056 : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have h_loc_10578 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : exists_integral_adjoint_separator D (-u 1 / u 3) = lam D u := by
    rw [neg_div, integral_adjoint_separator_neg]; rfl
  have wl : w (exists_integral_adjoint_separator D (-u 1 / u 3)) = L := by rw [hl, homogeneous_pred]
  have h_le_6593 : lam D u ≠ 0 := fun e => h_lt_325 (by rw [← homogeneous_pred, e, map_zero])
  have h_loc_22979 : w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : exists_integral_adjoint_separator D (u 0 / u 1) = is_term_binary_apply D u * lam D u := by
      unfold is_term_binary_apply; exact (div_mul_cancel₀ _ h_le_6593).symm
    rw [e, map_mul, homogeneous_pred, mul_pow]
    exact mul_le_mul' (curve_point_vanishing_of_fiber_hypotheses.trans h_le_8669) le_rfl
  have h_le_5523 : w (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := ratio_log_deriv_identity D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * exists_integral_adjoint_separator D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine seventh_pow_valuation_add_le ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' h_le_6335 le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact h_loc_22979
  have h_le_8550 : (w ((u 0 + u 1) / u 3) * w (sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have h_loc_10959 : u 1 * distinguished_field_element_5 D δ u = ((u 0 + u 1) / u 3) * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold distinguished_field_element_5; field_simp
    rw [h_loc_10959, map_div₀, homogeneous_pred, div_pow] at curve_point_bound_of_auxiliary_bounds
    have h_loc_2584 : w (((u 0 + u 1) / u 3) * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 h_lt_325)).1 curve_point_bound_of_auxiliary_bounds
    have bound_succ_of_transfer := valuation_factor_neg_sub D level_presentation_criterion exists_norm_reduction (div_ne_zero h1 h3) h_ne_zero_1056
    rw [← neg_div] at bound_succ_of_transfer
    have h_loc_10168 : w ((u 0 + u 1) / u 3) * w (sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - sec_103 D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl bound_succ_of_transfer
    refine (pow_le_pow_left₀ zero_le h_loc_10168 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact fourteenth_pow_le_of_seventh_pow_le h_le_3027 h_le_5523
    · rw [max_eq_left hh]; exact fourteenth_power_le_of_square_eq h_le_3027 h_loc_2584
  have h_le_7820 : (w ((u 0 + u 1) / u 3) * w (exists_integral_adjoint_separator D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    fourteenth_pow_le_of_seventh_pow_le h_le_3027 (by rw [wl, mul_pow]; exact mul_le_mul' h_le_6335 le_rfl)
  have h_le_2549 : (w ((u 0 + u 1) / u 3) * w (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    fourteenth_pow_le_of_seventh_pow_le h_le_3027 (by rw [← map_mul]; exact h_le_5523)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (exists_integral_adjoint_separator
      D (-u 1 / u 3))) (w (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := mul_max_pow_le h_le_8550 (mul_max_pow_le h_le_7820 h_le_2549)

  have hK : w 2 ^ 49 * w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_loc_4634]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have h_loc_20153 : SquareCornerBounds D w u := ⟨hnn, hc, by rw [analytic_tensor_entry, ← tez_100]; exact hc⟩
  have hac := weight_gap_estimate_of_height_bound.tuple_swap_eq_comp u
  have h_loc_18857 : SquareCornerBounds D w (exi_116 u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [weight_gap_estimate_of_height_bound.invariant_swap_blocks, hac, weight_gap_estimate_of_height_bound.level_seven_bound_perm]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [analytic_tensor_entry]; exact h_le_2175
    · show w (u 2 + u 3) < w (u 1)
      rw [tez_100]; exact h_le_2175
  have is_compatible_lie_extension : w (valuation_test_element D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_loc_6260 1 (valuation_test_element D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨h_loc_20153, rfl⟩)
    rw [hK] at n'
    unfold exists_fixed_tripotent_of_idempotent at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have split_variable_equiv : (∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0 =
        valuation_test_element D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [split_variable_equiv] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (valuation_test_element D δ q (exi_116 u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := h_loc_6260 (swap 0 2 * swap 1 3) (valuation_test_element D δ q (exi_116 u) / exi_116 u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨h_loc_18857, rfl⟩)
    rw [hK] at n'
    unfold exists_fixed_tripotent_of_idempotent at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have split_variable_equiv : (∏ i, exi_116 u i) ^ 2 * (valuation_test_element D δ q (exi_116 u) / exi_116 u 0) ^ 7 / exi_116 u 0 =
        valuation_test_element D δ q (exi_116 u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (valuation_test_element D δ q (exi_116 u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [split_variable_equiv] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have h_loc_14438 : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination h_loc_12619
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [h_loc_14438]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have h_loc_16573 : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [h_loc_14438, neg_div, Valuation.map_neg, rat]
  have h_loc_14814 : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have h_loc_439 : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [h_loc_14814, rat]
  have differential_height_of_truncation : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := scaled_gram_identity D δ q u h1b
  have hY := scaled_gram_identity D δ q (exi_116 u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show exi_116 u 0 = u 2 from rfl, show exi_116 u 1 = u 3 from rfl,
    show exi_116 u 3 = u 1 from rfl] at hY
  have h_loc_5364 : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have h_loc_14625 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [h_loc_12619]; field_simp
  have h_loc_4765 : exists_integral_adjoint_separator D (1 / (-u 1 / u 3)) = -exists_integral_adjoint_separator D (-u 1 / u 3) := by
    rw [one_div]; exact weight_gap_estimate_of_height_bound.log_deriv_inv_eq_neg_1 D h_loc_10578
  have h_loc_14082 : exists_integral_adjoint_separator D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D (-u 1 / u
      3) :=
    weight_gap_estimate_of_height_bound.adjoint_separator_sub D h_ne_zero_1056 h_loc_10578
  rw [h_loc_5364, h_loc_14625, h_loc_4765, h_loc_14082] at hY
  have h_loc_3779 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := recursive_weight_pair_identity D hu.ne h_loc_3779 hs0
  have h_loc_3471 := quadratic_constraint_expansion h_loc_10578 hg hX hY
  have evr_100 : w (valuation_test_element D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, h_loc_16573, one_pow, mul_one]; exact is_compatible_lie_extension
  have blm_100 : w ((-u 1 / u 3) ^ 2 * (valuation_test_element D δ q (exi_116 u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, differential_height_of_truncation, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := gram_le_size_sq D frob h_loc_10578 h_ne_zero_1056
  have def_100 : w (2 * (((u 0 + u 1) / u 3) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (mul_sq_seventh_le hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := dyadic_fiber_bound_1 hG hu h2 level_presentation_criterion frob h_loc_10578 h_ne_zero_1056
  have par_102 : w (((u 0 + u 1) / u 3) ^ 2 * (gram_form_eq_quadratic_of_sum D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (mul_sq_seventh_le hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (gram_form_eq_quadratic_of_sum D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + gram_form_eq_quadratic_of_sum D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - exists_integral_adjoint_separator D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (exists_integral_adjoint_separator D (-u 1 / u 3))) (w (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have auxiliary_height_bound : w (2 * (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact scaled_product_seventh_power_le h_le_6335 h_le_5523 h_le_3027
  have h_loc_11782 := seventh_pow_valuation_add_le (seventh_pow_valuation_add_le (valuation_sub_seventh_le (valuation_sub_seventh_le evr_100 blm_100)
    def_100) par_102) auxiliary_height_bound
  rw [← h_loc_3471] at h_loc_11782
  simp only [map_mul, wl, h_loc_439, h_loc_16573, mul_one, mul_pow] at h_loc_11782
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at h_loc_11782
  exact le_of_mul_le_mul_right h_loc_11782 (pow_pos (zero_lt_iff.2 h_lt_325) 7)

theorem global_directional_height_gap : IsFiniteOrbitCover → local_section_bound → universal_derivation_condition fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, w_arith.LevelSeven_1.o153732 D (C.S y).wei_121 u < w_arith.LevelSeven_1.f670928 D (C.S y).wei_121 u ∧
      ∀ d, w_arith.LevelSeven_1.o153732 D ((C.S y).w d) u < w_arith.LevelSeven_1.f670928 D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).wei_121 (lam D (ordered_tuple_of_valuation_lt (C.S y).wei_121 u)) = L ∧
      ∀ d, (C.S y).w d (lam D (ordered_tuple_of_valuation_lt ((C.S y).w d) u)) = L) →
    (∀ y, w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D (C.S y).wei_121 (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, w_arith.distance_configuration_condition.valuation_pair_condition_1 u (C.S y) L Θ) →
    ∀ y, w_arith.distance_configuration_condition.ComplexPeriodPresentation u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C hz L Θ h_loc_24748 h_loc_4634 hN y aev_102
  obtain ⟨q0, tan_101⟩ := (weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y).1
  have h_loc_20404 := (weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y).2 q0 tan_101
  have eval2_smul_of_is_homogeneous : (C.S y).wei_121 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, h_loc_6854, hΘ, h_loc_6292, h_le_5806, hO, -⟩ := hN y
  exact local_weighted_fiber_estimate hG h_loc_22023 ⟨eval2_smul_of_is_homogeneous, (C.S y).mul_vec_projection, tan_101, h_loc_20404.1, h_loc_20404.2, (hz y).1, (h_loc_24748 y).1, hL, h_loc_6854,
    h_loc_4634 y, hΘ, h_loc_6292, h_le_5806⟩ hO aev_102

end FiniteValuationSet

theorem number_field_absolute_value_bound_28 : number_field_abs_comparison_condition := by
  intro hG hQ K F _ _ _ _ _ D u h_loc_22023 h_loc_14065 B hB C x hx
  have hz := FiniteValuationSet.height_gap_propagates hG hQ K F D u h_loc_22023 h_loc_14065 B hB C x hx
  obtain ⟨L, hL, h_loc_6854, h_loc_24748⟩ := FiniteValuationSet.integer_conditions_fiber_estimate hG hQ h_loc_22023 h_loc_14065 hB C hz
  obtain ⟨Θ, hΘ, h_loc_6292, h_le_5806, h_loc_4634⟩ :=
    FiniteValuationSet.exists_uniform_directional_gap hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hz L hL h_loc_6854 h_loc_24748
  have hN : ∀ y, w_arith.distance_configuration_condition.valuation_pair_condition_1 u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, tan_101⟩ := (FiniteValuationSet.weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y).1
    have h_loc_20404 := (FiniteValuationSet.weight_gap_estimate_of_height_bound.polynomial_subspace_of_finite_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y).2 q0 tan_101
    have eval2_smul_of_is_homogeneous : (C.S y).wei_121 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, h_loc_6854, hΘ, h_loc_6292, h_le_5806, ?_, fun e => ?_⟩
    · exact FiniteValuationSet.generic_valuation_estimate hG h_loc_22023
        ⟨eval2_smul_of_is_homogeneous, (C.S y).mul_vec_projection, tan_101, h_loc_20404.1, h_loc_20404.2, (hz y).1, (h_loc_24748 y).1, hL, h_loc_6854, h_loc_4634 y, hΘ, h_loc_6292, h_le_5806⟩
    · have htwo := FiniteValuationSet.weight_gap_estimate_of_height_bound.directional_two (C.S y) e
      have hBC := FiniteValuationSet.weight_gap_estimate_of_height_bound.universal_derivation_of_orbit_cover hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y e
      have hBA := (FiniteValuationSet.weight_gap_estimate_of_height_bound.base_comparisons hG hQ K F D u h_loc_22023 h_loc_14065 B hB C y e).1
      have h_lt_467 : (C.S y).w e 2 < 1 := by rw [htwo]; exact eval2_smul_of_is_homogeneous
      exact FiniteValuationSet.generic_valuation_estimate hG h_loc_22023
        ⟨h_lt_467, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (h_loc_24748 y).2 e, hL, h_loc_6854,
          hBA.trans (h_loc_4634 y), hΘ, h_loc_6292, h_le_5806⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    FiniteValuationSet.global_directional_height_gap hG hQ K F D u h_loc_22023 h_loc_14065 B hB C hz L Θ h_loc_24748 h_loc_4634 hN y⟩⟩

end w_arith.distance_configuration_condition
