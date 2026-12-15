import P.ValuedDerivationCondition_M73788

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations
open Classical w_arith.BaseValGeom Equiv

namespace FiniteValuationBounds_1

def differential_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (f670928 D w u) (Finset.univ.sup fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k))

theorem quadruple_norm_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem log_deriv_inv_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D x⁻¹ = -exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem pair_height_comm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2 : u j * u i * (-exists_integral_adjoint_separator D (u i / u j)) ^ 7 = -(u i * u j * exists_integral_adjoint_separator D (u i / u j) ^ 7) := by ring
  rw [e, log_deriv_inv_4, e2, Valuation.map_neg]

theorem pair_weight_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [quadruple_norm_perm]
  rfl

theorem derivative_height_comp_perm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  simp only [pair_weight_perm_1]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem pair_value_unordered_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pair_height_comm D w u _ _

theorem swap_tuple_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (a b c d : Fin 4)
    (hT : ∀ j, Equiv.swap (1 : Fin 4) i.succ j = ![a, b, c, d] j) :
    o153732 D w (mul_eq_map_inv_of_inv_eq i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold o153732
  rw [show mul_eq_map_inv_of_inv_eq i u = u ∘ (Equiv.swap (1 : Fin 4) i.succ : Equiv.Perm (Fin 4)) from rfl,
    pair_weight_perm_1, pair_weight_perm_1, hT, hT, hT, hT]
  rfl

theorem four_index_pairing_cases : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem not_square_corner_bounds_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (int_109 : ¬ exists_transformed_value_lt_threshold D w u) (σ : Equiv.Perm (Fin 4)) :
    ¬ SquareCornerBounds D w (u ∘ σ) := by
  intro hN
  apply int_109
  have hlt : o153732 D w (u ∘ σ) < f670928 D w u := by
    have := hN.1
    rwa [derivative_height_comp_perm_1] at this
  unfold o153732 at hlt
  simp only [pair_weight_perm_1] at hlt
  have h := four_index_pairing_cases (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [pair_value_unordered_congr D w u _ _ _ _ h1, pair_value_unordered_congr D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [swap_tuple_identity D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [swap_tuple_identity D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [swap_tuple_identity D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [swap_tuple_identity D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [swap_tuple_identity D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [swap_tuple_identity D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt

theorem generic_fiberwise_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w_arith.LevelSeven_1.Com_101 D u) (σ : Equiv.Perm (Fin 4)) :
    w_arith.LevelSeven_1.Com_101 D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem seventh_pow_le_iff {a b : Γ} : a ^ 7 ≤ b ^ 7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem pow_seven_lt_pow_seven_iff {a b : Γ} : a ^ 7 < b ^ 7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem weighted_value_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (E : F) :
    exists_fixed_tripotent_of_idempotent w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold exists_fixed_tripotent_of_idempotent
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl

theorem valuation_mul_pow_seven_div {F : Type} [Field F] (w : Valuation F Γ) (P x y : F) :
    w (P * x ^ 7 / y) = w P / w y * w x ^ 7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]

theorem dyadic_quadratic_estimate_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (h_le_634 : number_field_tuple_bound) (h_loc_1176 : valuation_extension_hypothesis)
    (int_109 : ¬ exists_transformed_value_lt_threshold D w u) :
    differential_valuation D w δ u ≠ 0 ∧ ∀ (σ : Equiv.Perm (Fin 4)) (E : F), valuation_constraint D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ differential_valuation D w δ u ^ 2 ∧
      (valued_derivation_condition_1 D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) = differential_valuation D w δ u ^ 2) ∧
      (¬ valued_derivation_condition_1 D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) < differential_valuation D w δ u ^ 2) := by
  have hS : ∀ σ : Equiv.Perm (Fin 4), w_arith.LevelSeven_1.Com_101 D (u ∘ σ) := generic_fiberwise_relations_perm D u hu
  have h_loc_691 := h_loc_1176 K F D u hu w δ q h2 hA hF
  have h_loc_4634 : w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u = differential_valuation D w δ u ^ 14 := by
    unfold w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons
    simp only [int_109, ↓reduceDIte]
    rfl
  have h_le_3817 : differential_valuation D w δ u ^ 14 = (differential_valuation D w δ u ^ 2) ^ 7 := by rw [← pow_mul]
  have hM : differential_valuation D w δ u ≠ 0 := by
    intro h
    apply h_loc_691.1
    rw [h_loc_4634, h]
    exact zero_pow (by norm_num)
  have hM2 : differential_valuation D w δ u ^ 2 ≠ 0 := pow_ne_zero _ hM
  have hR : ∀ τ : Equiv.Perm (Fin 4), w_arith.LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ (u ∘ τ) = (differential_valuation D w δ u ^ 2) ^ 7 := by
    intro τ
    rw [h_loc_691.2.1 τ, h_loc_4634, h_le_3817]
  have hle : ∀ (σ : Equiv.Perm (Fin 4)) (E : F), valuation_constraint D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ differential_valuation D w δ u ^ 2 := by
    intro σ E hE
    have h := ((h_le_634 K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [weighted_value_perm, hR] at h
    exact seventh_pow_le_iff.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, hle_121, h_loc_6260⟩ := hr
    have hT' : w ((∏ i, u i) ^ 2 * E' ^ 7 / u (τ 0)) = differential_valuation D w δ u ^ 2 := by
      rw [weighted_value_perm, h_loc_4634, h_le_3817] at h_loc_6260
      exact le_antisymm (seventh_pow_le_iff.1 h_loc_6260.le) (seventh_pow_le_iff.1 h_loc_6260.ge)
    have h_lt_505 : (τ⁻¹ * σ : Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have double_block_equiv_1 : valuation_constraint D w δ q ((u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((h_le_634 K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' hle_121).2 _ E h_lt_505 double_block_equiv_1
    rw [weighted_value_perm, hR, show w 2 ^ 49 = (w 2 ^ 7) ^ 7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := seventh_pow_le_iff.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i) ^ 2) / w (u (σ 0)) with hC
    rw [valuation_mul_pow_seven_div] at hT' hd' ⊢
    have h_loc_8971 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt : C * w (E' - E) ^ 7 < C * w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ h_loc_8971)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine pow_seven_lt_pow_seven_iff.1 (lt_of_not_ge fun has_independent_restrictions => ?_)
      exact absurd (mul_le_mul_right has_independent_restrictions C) (not_le.2 hlt)
    have hw : w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [weighted_value_perm, h, h_loc_4634, h_le_3817]

theorem log_deriv_mul_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g * h) = exists_integral_adjoint_separator D g + exists_integral_adjoint_separator D h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem pair_height_of_lt_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) (i j : Fin 4) (hij : i ≠ j)
    (hi : w (u i) < n746359 w u) (hj : w (u j) < n746359 w u) : pp D w u i j < f670928 D w u := by
  classical
  have eva_108 : ∀ m, u m ≠ 0 := hu.ne
  have lie_103 : n746359 w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have h_loc_21313 : w (u k) = n746359 w u := hk.symm
  have hom : exists_integral_adjoint_separator D (u i / u j) = exists_integral_adjoint_separator D (u i / u k) - exists_integral_adjoint_separator D (u j / u k) := by
    have hq : u i / u k = (u i / u j) * (u j / u k) := by
      field_simp [eva_108 i, eva_108 j, eva_108 k]
    have := log_deriv_mul_15 D (u i / u j) (u j / u k) (div_ne_zero (eva_108 i) (eva_108 j))
      (div_ne_zero (eva_108 j) (eva_108 k))
    rw [← hq] at this
    rw [this]
    ring
  have hle : ∀ c : Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ f670928 D w u := fun c =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2 : (0 : Γ) < n746359 w u ^ 2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 lie_103).symm
  rcases eq_or_ne (w (exists_integral_adjoint_separator D (u i / u j))) 0 with h0 | h0
  ·
    have h_loc_7329 : pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [h_loc_7329]
    obtain ⟨a, b, hab⟩ := hu.mat_109
    have hpab : pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 lie_103)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (eva_108 a) (eva_108 b)) (pow_ne_zero 7 ?_)
      unfold exists_integral_adjoint_separator
      exact div_ne_zero hab (div_ne_zero (eva_108 a) (eva_108 b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have h_le_4465 : w (exists_integral_adjoint_separator D (u i / u j)) ≤ max (w (exists_integral_adjoint_separator D (u i / u k))) (w (exists_integral_adjoint_separator D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key : ∀ a b : Fin 4, w (u b) < n746359 w u →
        w (exists_integral_adjoint_separator D (u i / u j)) ≤ w (exists_integral_adjoint_separator D (u a / u k)) →
        w (u a) * w (u b) = w (u i) * w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, h_loc_21313]
      have hx0 : (0 : Γ) < w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have h_loc_24808 : w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤ w (exists_integral_adjoint_separator D (u a / u k)) ^ 7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0 : (0 : Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (eva_108 a)).symm
      calc w (u a) * w (u b) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7
          < w (u a) * n746359 w u * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a) * n746359 w u * w (exists_integral_adjoint_separator D (u a / u k)) ^ 7 := mul_le_mul_of_nonneg_left h_loc_24808 zero_le
    rcases le_total (w (exists_integral_adjoint_separator D (u j / u k))) (w (exists_integral_adjoint_separator D (u i / u k))) with hxy | hxy
    · have hx : w (exists_integral_adjoint_separator D (u i / u j)) ≤ w (exists_integral_adjoint_separator D (u i / u k)) := by
        simpa [max_eq_left hxy] using h_le_4465
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx : w (exists_integral_adjoint_separator D (u i / u j)) ≤ w (exists_integral_adjoint_separator D (u j / u k)) := by
        simpa [max_eq_right hxy] using h_le_4465
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))

theorem prod_fin_four_perm {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]

theorem permuted_pair_height_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (σ : Equiv.Perm (Fin 4))
    (h0 : w (u (σ 0)) < n746359 w u) (h2 : w (u (σ 2)) = n746359 w u) (h3 : w (u (σ 3)) = n746359 w u)
    (hE : w ((∏ i, u i) ^ 2 * ((u ∘ σ) 0 * transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2) ^ 7 / u (σ 0)) = M ^ 2)
    (hle_121 : w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2)) ^ 7 / u (σ 2)) ≤
      M ^ 2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i) * recursive_weight_bound D (u ∘ σ) ^ 7) / n746359 w u ^ 4 = M := by
  have hP := prod_fin_four_perm u σ
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg : recursive_weight_bound D (u ∘ σ) = exists_integral_adjoint_separator D (u (σ 0) / u (σ 1)) + exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) := rfl
  generalize hH : transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE hle_121
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN : n746359 w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0 : Γ) < n746359 w u := zero_lt_iff.2 hN
  have hM' : (0 : Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with h_loc_20177
  set o := exists_integral_adjoint_separator D (u (σ 1) / u (σ 3)) with ho
  set def_101 := exists_integral_adjoint_separator D (u (σ 0) / u (σ 1)) with h_le_1058
  set ist_100 := exists_integral_adjoint_separator D (u (σ 2) / u (σ 3)) with h_loc_17390
  set N := n746359 w u with h_loc_22791
  set C : F := P ^ 2 / (u (σ 0) * u (σ 2)) with hC
  have analytic_geometry : w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X : F := u (σ 2) * (u (σ 0) * H / u (σ 2) ^ 2 + o * (def_101 + ist_100) / u (σ 2)) with hX
  set Y : F := u (σ 0) * (H / u (σ 2)) with hY
  set Z : F := o * (def_101 + ist_100) with int_109
  have h_loc_8374 : X - Y = Z := by
    rw [hX, hY, int_109]; field_simp; ring
  have residue_coordinate_1 : C * X ^ 7 =
      P ^ 2 * (u (σ 0) * H / u (σ 2) ^ 2 + o * (def_101 + ist_100) / u (σ 2)) ^ 7 / u (σ 0) *
        u (σ 2) ^ 6 := by
    rw [hC, hX]; field_simp; ring
  have split_variable_equiv : C * Y ^ 7 = P ^ 2 * (H / u (σ 2)) ^ 7 / u (σ 2) * u (σ 0) ^ 6 := by
    rw [hC, hY]; field_simp
  have eZ : C * Z ^ 7 = (u (σ 1) * u (σ 3) * o ^ 7) * (P * (def_101 + ist_100) ^ 7) := by
    rw [hC, int_109, hP]; field_simp
  have h_loc_23815 : w (C * X ^ 7) = M ^ 2 * N ^ 6 := by
    rw [residue_coordinate_1, map_mul, hE, map_pow, h2]
  have h_loc_11377 : w (C * Y ^ 7) < M ^ 2 * N ^ 6 := by
    rw [split_variable_equiv, map_mul, map_pow]
    calc _ ≤ M ^ 2 * w (u (σ 0)) ^ 6 := mul_le_mul_of_nonneg_right hle_121 zero_le
      _ < M ^ 2 * N ^ 6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX : w Y < w X := by
    have h := h_loc_11377
    rw [← h_loc_23815, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have coordinate_image : w (u (σ 1) * u (σ 3) * o ^ 7) * w (P * (def_101 + ist_100) ^ 7) = M ^ 2 * N ^ 6 := by
    rw [← map_mul, ← eZ, ← h_loc_8374, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, h_loc_23815]
  have h_le_2568 : pp D w u (σ 1) (σ 3) * (w (P * (def_101 + ist_100) ^ 7) / N ^ 4) = M ^ 2 := by
    unfold pp
    rw [div_mul_div_comm, coordinate_image, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have h_loc_5358 : M ≤ w (P * (def_101 + ist_100) ^ 7) / N ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M * M = M ^ 2 := (sq M).symm
      _ = _ := h_le_2568.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN' _
  have polynomial_relations : (0 : Γ) < N ^ 4 := pow_pos hN' _
  have h_le_3210 : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have e1 : w (P * def_101 ^ 7) / N ^ 4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← h_loc_22791, hP, show u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) * def_101 ^ 7 =
      u (σ 0) * u (σ 1) * def_101 ^ 7 * (u (σ 2) * u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, h_le_3210, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2 : w (P * ist_100 ^ 7) / N ^ 4 =
      pp D w u (σ 2) (σ 3) * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := by
    unfold pp
    rw [← h_loc_22791, div_mul_div_comm, ← h_le_3210, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx : w (u (σ 0)) * w (u (σ 1)) / N ^ 2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0)) * N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N * N := mul_lt_mul_of_pos_right h0 hN'
      _ = N ^ 2 := (sq N).symm
  have hlt : w (P * ist_100 ^ 7) / N ^ 4 < M := by
    rw [e2]
    calc _ ≤ M * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add def_101 ist_100
  rcases le_total (w ist_100) (w def_101) with h | h
  · rw [max_eq_left h] at hsum
    have h_le_3549 : w (P * (def_101 + ist_100) ^ 7) / N ^ 4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right polynomial_relations, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (h_loc_5358.trans h_le_3549), le_antisymm (h_le_3549.trans (hpp _ _)) h_loc_5358⟩
  · rw [max_eq_right h] at hsum
    have h_loc_10168 : w (P * (def_101 + ist_100) ^ 7) / N ^ 4 ≤ w (P * ist_100 ^ 7) / N ^ 4 := by
      rw [div_le_div_iff_of_pos_right polynomial_relations, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (h_loc_5358.trans_lt (h_loc_10168.trans_lt hlt)) (lt_irrefl _)

theorem log_derivative_mul_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh : w g * w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g * h) - g * δ h - h * δ g) / (w g * w h)
      ≤ w 2 * (w g * w h) / (w g * w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]

theorem valuation_delta_one_le_1 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem valuation_half_le_one_2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) (e : F)
    (he : w e ≤ w 2) : w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e * (w 2)⁻¹ ≤ w 2 * (w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)

theorem valuation_mul_le_right {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (ha : w a ≤ 1) :
    w (a * b) ≤ w b := by
  rw [map_mul]
  calc w a * w b ≤ 1 * w b := mul_le_mul_left ha _
    _ = w b := one_mul _

theorem reciprocal_ratio_automorphy_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    w (sec_103 D δ (1 / y) (x / y)) ≤ max (w (sec_103 D δ x y)) (max (w (exists_integral_adjoint_separator D (x / y))) (w (exists_integral_adjoint_separator D y))) := by
  by_cases h_loc_8089 : (2 : F) = 0
  · have : sec_103 D δ (1 / y) (x / y) = 0 := by simp [sec_103, h_loc_8089]
    rw [this, map_zero]
    exact zero_le
  have h_loc_21159 := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h_loc_21159
  have h_loc_20842 := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h_loc_20842
  have h_loc_3282 : D (x / y) = (D x - x / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -h_loc_21159
  have h_loc_13785 : D (1 / y) = -(1 / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -h_loc_20842
  set e2 := δ (1 / y) / (1 / y) + δ y / y with intertwine_transformed_operator
  set spe_100 := δ (x / y) / (x / y) - δ x / x + δ y / y with h_loc_4200
  have local_valuation_transfer_of_variable_family : sec_103 D δ (1 / y) (x / y) =
      sec_103 D δ x y + e2 / 2 * exists_integral_adjoint_separator D (x / y) + spe_100 / 2 * exists_integral_adjoint_separator D y := by
    simp only [sec_103, symbol, exists_integral_adjoint_separator, intertwine_transformed_operator, h_loc_4200]
    rw [h_loc_3282, h_loc_13785]
    field_simp
    ring
  have blm_100 : w e2 ≤ w 2 := by
    have h1 := log_derivative_mul_error_bound w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e : e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [intertwine_transformed_operator]; ring
    rw [e]
    exact Valuation.map_sub_le w (valuation_delta_one_le_1 w δ hA) h1
  have def_100 : w spe_100 ≤ w 2 := by
    have h1 := log_derivative_mul_error_bound w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e : spe_100 = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [h_loc_4200]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [local_valuation_transfer_of_variable_family]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (valuation_mul_le_right w _ _ (valuation_half_le_one_2 w h_loc_8089 e2 blm_100)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (valuation_mul_le_right w _ _ (valuation_half_le_one_2 w h_loc_8089 spe_100 def_100)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem weighted_pow_seven_le_of_max (c X A B E M : Γ) (hX : X ≤ max A (max B E)) (hA : c * A ^ 7 ≤ M)
    (hB : c * B ^ 7 ≤ M) (hE : c * E ^ 7 ≤ M) : c * X ^ 7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE

theorem cancel_successive_powers (a X N : Γ) (hN : N ≠ 0) (k m : ℕ) (hm : m = k + 1) :
    a * N ^ k * X / N ^ m = a / N * X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a * N ^ k * X * ((N ^ k)⁻¹ * N⁻¹) = N ^ k * (N ^ k)⁻¹ * (a * N⁻¹ * X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]

theorem cancel_square_denominator (a X N : Γ) (hN : N ≠ 0) : a * N * X / N ^ 2 = a / N * X := by
  have h := cancel_successive_powers a X N hN 1 2 rfl
  rwa [pow_one] at h

theorem valuation_automorphy_factor_comm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (sec_103 D δ g h) = w (sec_103 D δ h g) := by
  have e : sec_103 D δ g h = - sec_103 D δ h g := by unfold sec_103 symbol; ring
  rw [e, Valuation.map_neg]

theorem pairwise_derivative_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : w 2 < 1)
    (hA : WeightedFiberEstimate 2 w δ) (M : Γ) (hpp : ∀ i j, pp D w u i j ≤ M)
    (hjk : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l : Fin 4) (hij : i ≠ j) (intermediate_valuation_condition_holds_2 : i ≠ l)
    (hjl : j ≠ l) (hN : ∀ m, m ≠ i → w (u m) = n746359 w u) :
    w (u i) / n746359 w u * w (sec_103 D δ (u l / u j) (u i / u j)) ^ 7 ≤ M := by
  have lie_103 : n746359 w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc : w (u i) / n746359 w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i) * (n746359 w u)⁻¹ ≤ n746359 w u * (n746359 w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ lie_103
  have height_bound_prod : w (∏ k, u k) = w (u i) * n746359 w u ^ 3 := by
    have e : ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, n746359 w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have h_loc_4432 : ∀ p q, p ≠ q → w (u i) / n746359 w u * w (exists_integral_adjoint_separator D (u p / u q)) ^ 7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp : p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), cancel_square_denominator _ _ _ lie_103] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq : q = i
      · rw [hq] at h ⊢
        rw [mul_comm (n746359 w u) (w (u i)), cancel_square_denominator _ _ _ lie_103] at h
        exact h
      · rw [hN q hq, ← pow_two (n746359 w u), mul_div_right_comm, div_self (pow_ne_zero 2 lie_103),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base : ∀ m a b d : Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / n746359 w u * w (sec_103 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold jacobian_matrix_identity at h
    rw [quadruple_norm_perm] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, height_bound_prod,
      cancel_successive_powers _ _ _ lie_103 3 4 rfl, ha, hb, hd] at h
    exact h
  have ope_100 : ∀ a b d : Fin 4, w (u i) / n746359 w u * w (sec_103 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / n746359 w u * w (sec_103 D δ (u b / u d) (u a / u d)) ^ 7 ≤ M := by
    intro a b d h
    rwa [valuation_automorphy_factor_comm_1]
  have eventually_exists_algebraic_model : ∀ a b d : Fin 4, a ≠ b → b ≠ d →
      w (u i) / n746359 w u * w (sec_103 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / n746359 w u * w (sec_103 D δ (u d / u b) (u a / u b)) ^ 7 ≤ M := by
    intro a b d hab noe_100 h
    have e := reciprocal_ratio_automorphy_bound D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact weighted_pow_seven_le_of_max _ _ _ _ _ _ e h (h_loc_4432 a b hab) (h_loc_4432 b d noe_100)
  clear hpp hjk height_bound_prod hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl intermediate_valuation_condition_holds_2
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| ope_100 _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| ope_100 _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| ope_100 _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact ope_100 _ _ _ <| eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact eventually_exists_algebraic_model _ _ _ (by decide) (by decide) <| ope_100 _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)

theorem generic_relations_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem seventh_power_max_bound {c B a b : Γ} (ha : c * a ^ 7 ≤ B) (hb : c * b ^ 7 ≤ B) :
    c * max a b ^ 7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem quadratic_fiber_valuation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (h_le_3523 : LocalGeneratingSystemBounds) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1 : w (u 1) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (polynomial_relation_iff : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (combined_bound_eq : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 1 * (w ((∏ i, u i) * recursive_weight_bound D u ^ 7) / n746359 w u ^ 4) < M ^ 2 := by
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have hw0 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have h_le_1119 : 0 < n746359 w u := hu1 ▸ hw0 _ (eva_108 1)
  have h_lt_1269 : 0 < M := zero_lt_iff.mpr hM
  have ha0 : w (u 0) ≤ n746359 w u := by
    unfold n746359
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have h_loc_11437 : ∀ m, m ≠ (0 : Fin 4) → w (u m) = n746359 w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have h_loc_15441 : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (sec_103 D δ (u l / u 1) (u 0 / u 1)) ^ 7 ≤ M * n746359 w u := by
    intro l hlo_200 level_ne_one
    have h := pairwise_derivative_estimate D w δ u eva_108 h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm hlo_200)
      (Ne.symm level_ne_one) h_loc_11437
    rwa [div_mul_eq_mul_div, div_le_iff₀ h_le_1119] at h
  have hom : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (exists_integral_adjoint_separator D (u l / u 1)) ^ 7 ≤ M * n746359 w u := by
    intro l hlo_200 level_ne_one
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos h_le_1119 2), map_mul, map_mul, map_pow, h_loc_11437 l hlo_200, hu1] at h
    refine (mul_le_mul_iff_of_pos_right h_le_1119).mp ?_
    calc w (u 0) * w (exists_integral_adjoint_separator D (u l / u 1)) ^ 7 * n746359 w u
        ≤ n746359 w u * w (exists_integral_adjoint_separator D (u l / u 1)) ^ 7 * n746359 w u := by
          gcongr
      _ = n746359 w u * n746359 w u * w (exists_integral_adjoint_separator D (u l / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * n746359 w u ^ 2 := h
      _ = M * n746359 w u * n746359 w u := by rw [pow_two, mul_assoc]
  have h_le_880 : w (u 0) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 ≤ M * n746359 w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos h_le_1119 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right h_le_1119).mp ?_
    calc w (u 0) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 * n746359 w u
        = w (u 0) * n746359 w u * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * n746359 w u ^ 2 := h
      _ = M * n746359 w u * n746359 w u := by rw [pow_two, mul_assoc]
  set m : Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (exists_integral_adjoint_separator D (u 0 / u 1))) with hm
  have hmM : w (u 0) * m ^ 7 ≤ M * n746359 w u := by
    refine seventh_power_max_bound (seventh_power_max_bound ?_ ?_) h_le_880
    · exact seventh_power_max_bound (h_loc_15441 3 (by decide) (by decide))
        (seventh_power_max_bound (hom 3 (by decide) (by decide)) h_le_880)
    · exact seventh_power_max_bound (h_loc_15441 2 (by decide) (by decide))
        (seventh_power_max_bound (hom 2 (by decide) (by decide)) h_le_880)
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s0 : σ 0 = 2 := by rw [hσ]; decide
  have s1 : σ 1 = 3 := by rw [hσ]; decide
  have s2 : σ 2 = 0 := by rw [hσ]; decide
  have mul_vec_eq_zero_of_det_ne_zero : σ 3 = 1 := by rw [hσ]; decide
  have h_loc_23592 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0 : (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1 : (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2 : (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3 : (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, mul_vec_eq_zero_of_det_ne_zero]
  have hK := (h_le_3523 K F D (u ∘ σ) (generic_relations_perm_invariant D u hu σ) w δ q h2 hA hF
    (by rw [quadruple_norm_perm, v3]; exact hu1)).2
  simp only [recursive_weight_bound, v0, v1, v2, v3] at hK
  set A := transfer_derivation_bounds D δ q (u ∘ σ) with h_arg_14139
  set B := transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with h_arg_4920
  have h_loc_21978 := polynomial_relation_iff σ s0
  rw [s0] at h_loc_21978
  have h_loc_15197 := combined_bound_eq (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) h_loc_23592
  have hc : u ∘ ⇑(σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, h_loc_23592] at h_loc_15197
  set K0 := u 3 ^ 2 * A + u 2 ^ 2 * B -
    u 2 * u 3 * exists_integral_adjoint_separator D (u 0 / u 1) * (exists_integral_adjoint_separator D (u 2 / u 3) + exists_integral_adjoint_separator D (u 0 / u 1)) with hK0
  have hS : w K0 ≤ w 2 * (n746359 w u * m) ^ 2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := exists_integral_adjoint_separator D (u 0 / u 1) * recursive_weight_bound D u with hT
  have h_loc_17865 : T = u 3 * (A / u 2) + u 2 * (B / u 3) - K0 / (u 2 * u 3) := by
    rw [hT, hK0, recursive_weight_bound]
    field_simp [eva_108 2, eva_108 3]
    ring
  have h_le_3913 : w T ≤
      max (max (w (u 3 * (A / u 2))) (w (u 2 * (B / u 3)))) (w (K0 / (u 2 * u 3))) := by
    rw [h_loc_17865]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos h_le_1119 2) (pow_pos h_le_1119 4)), ← map_mul]
  have int_109 : u 0 * u 1 * exists_integral_adjoint_separator D (u 0 / u 1) ^ 7 * ((∏ i, u i) * recursive_weight_bound D u ^ 7) = C * T ^ 7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [int_109]
  have hY : ∀ Y, w T ≤ w Y → w (C * Y ^ 7) < M ^ 2 * (n746359 w u ^ 2 * n746359 w u ^ 4) →
      w (C * T ^ 7) < M ^ 2 * (n746359 w u ^ 2 * n746359 w u ^ 4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T ^ 7), map_mul w C (Y ^ 7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have h_le_5182 : n746359 w u ^ 2 * n746359 w u ^ 4 = n746359 w u ^ 6 := by rw [← pow_add]
  rw [h_le_5182] at hY ⊢
  rcases le_max_iff.mp h_le_3913 with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e : C * (u 3 * (A / u 2)) ^ 7 = (∏ i, u i) ^ 2 * (A / u 2) ^ 7 / u 2 * u 3 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [eva_108 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos h_le_1119 6)).mpr h_loc_21978
    · refine hY _ h ?_
      have e : C * (u 2 * (B / u 3)) ^ 7 = (∏ i, u i) ^ 2 * (B / u 3) ^ 7 / u 3 * u 2 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [eva_108 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos h_le_1119 6)).mpr h_loc_15197
  · refine hY _ h ?_
    have e : C * (K0 / (u 2 * u 3)) ^ 7 * (u 2 ^ 6 * u 3 ^ 6) = u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7 := by
      rw [hC]
      field_simp [eva_108 2, eva_108 3]
    have hw : w (u 2 ^ 6 * u 3 ^ 6) = n746359 w u ^ 6 * n746359 w u ^ 6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C * (K0 / (u 2 * u 3)) ^ 7) * (n746359 w u ^ 6 * n746359 w u ^ 6) =
        w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos h_le_1119 6) (pow_pos h_le_1119 6))).mp ?_
    rw [e']
    have h7 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) = w (u 0) ^ 2 * n746359 w u ^ 2 * w K0 ^ 7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0) ^ 2 * n746359 w u ^ 2 * (w 2 * (n746359 w u * m) ^ 2) ^ 7 := by
          gcongr
      _ = w 2 ^ 7 * ((w (u 0) * m ^ 7) ^ 2 * n746359 w u ^ 16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show n746359 w u ^ 16 = n746359 w u ^ 2 * n746359 w u ^ (2 * 7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2 ^ 7 * ((M * n746359 w u) ^ 2 * n746359 w u ^ 16) := by
          gcongr
      _ < (M * n746359 w u) ^ 2 * n746359 w u ^ 16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos h_lt_1269 h_le_1119) 2)
            (pow_pos h_le_1119 16)) h7
      _ = M ^ 2 * n746359 w u ^ 6 * (n746359 w u ^ 6 * n746359 w u ^ 6) := by
          have e1 : (M * n746359 w u) ^ 2 * n746359 w u ^ 16 = M ^ 2 * n746359 w u ^ 18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2 : M ^ 2 * n746359 w u ^ 6 * (n746359 w u ^ 6 * n746359 w u ^ 6) = M ^ 2 * n746359 w u ^ 18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]

theorem generic_relations_relabel {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (τ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem permuted_bracket_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (ρ : Equiv.Perm (Fin 4)) :
    jacobian_matrix_identity D w δ (u ∘ ρ) =
      w ((∏ i, u i) * sec_103 D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3)) ^ 7) / n746359 w u ^ 4 := by
  unfold jacobian_matrix_identity
  rw [quadruple_norm_perm, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl

theorem valuation_prod_log_deriv_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c e : Fin 4)
    (hP : ∏ i, u i = u a * u b * (u c * u e)) :
    w ((∏ i, u i) * exists_integral_adjoint_separator D (u a / u b) ^ 7) / n746359 w u ^ 4 ≤ pp D w u a b := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add],
    show u a * u b * (u c * u e) * exists_integral_adjoint_separator D (u a / u b) ^ 7 =
      u a * u b * exists_integral_adjoint_separator D (u a / u b) ^ 7 * (u c * u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)

theorem normalized_factor_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (P : F) (N : Γ) (g h : F) :
    w (P * sec_103 D δ g h ^ 7) / N = w (P * sec_103 D δ h g ^ 7) / N := by
  have e : sec_103 D δ g h = -sec_103 D δ h g := by
    unfold sec_103 symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]

theorem weighted_pair_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (P : F) (N M : Γ) (a b c : Fin 4)
    (h1 : w (P * sec_103 D δ (u a / u c) (u b / u c) ^ 7) / N ≤ M)
    (h3 : w (P * exists_integral_adjoint_separator D (u a / u b) ^ 7) / N ≤ M) (h4 : w (P * exists_integral_adjoint_separator D (u b / u c) ^ 7) / N ≤ M) :
    w (P * sec_103 D δ (u c / u b) (u a / u b) ^ 7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := reciprocal_ratio_automorphy_bound D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key : ∀ z : F, w (sec_103 D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P * sec_103 D δ (1 / (u b / u c)) (u a / u c / (u b / u c)) ^ 7) / N ≤
        w (P * z ^ 7) / N := by
    intro z hz
    have hmono : ∀ A B : Γ, A ≤ B → w P * A ^ 7 / N ≤ w P * B ^ 7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4

theorem dyadic_fiber_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (h_le_3523 : LocalGeneratingSystemBounds) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0 : w (u 0) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (polynomial_relation_iff : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (combined_bound_eq : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 1 0 * (w ((∏ i, u i) * recursive_weight_bound D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 7) /
      n746359 w u ^ 4) < M ^ 2 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hτ
  have e0 : τ 0 = 1 := by rw [hτ]; decide
  have e1 : τ 1 = 0 := by rw [hτ]; decide
  have e2 : τ 2 = 3 := by rw [hτ]; decide
  have spe_100 : τ 3 = 2 := by rw [hτ]; decide
  have eva_108 := hu.ne
  have hP : ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN : n746359 w (u ∘ τ) = n746359 w u := quadruple_norm_perm w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have height_condition_finitely_generated_subfield : ∀ a b c e : Fin 4, ∏ i, u i = u a * u b * (u c * u e) →
      w ((∏ i, u i) * exists_integral_adjoint_separator D (u a / u b) ^ 7) / n746359 w u ^ 4 ≤ M := fun a b c e h =>
    (valuation_prod_log_deriv_ratio D w u eva_108 a b c e h).trans (hpp a b)
  have com_109 : w ((∏ i, u i) * sec_103 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 0
    rw [permuted_bracket_formula] at this
    exact this
  have shifted_commutator_sandwich_eq_zero : w ((∏ i, u i) * sec_103 D δ (u 0 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 1
    rw [permuted_bracket_formula] at this
    exact this
  have mul_106 : w ((∏ i, u i) * sec_103 D δ (u 0 / u 3) (u 1 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 2
    rw [permuted_bracket_formula, normalized_factor_swap] at this
    exact this
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : w ((∏ i, u i) * sec_103 D δ (u 1 / u 0) (u 2 / u 0) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 3
    rw [permuted_bracket_formula] at this
    exact this
  have h_lt_250 : ∀ k, jacobian_matrix_identity D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ * Equiv.swap 0 k) from rfl, permuted_bracket_formula]
    fin_cases k
    · show w ((∏ i, u i) * sec_103 D δ (u 0 / u 2) (u 3 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [normalized_factor_swap]
      exact weighted_pair_estimate D w δ h2 hA u eva_108 _ _ M 0 2 3 shifted_commutator_sandwich_eq_zero
        (height_condition_finitely_generated_subfield 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (height_condition_finitely_generated_subfield 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * sec_103 D δ (u 1 / u 2) (u 3 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [normalized_factor_swap]
      exact weighted_pair_estimate D w δ h2 hA u eva_108 _ _ M 1 2 3 com_109
        (height_condition_finitely_generated_subfield 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (height_condition_finitely_generated_subfield 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * sec_103 D δ (u 0 / u 2) (u 1 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      exact weighted_pair_estimate D w δ h2 hA u eva_108 _ _ M 1 2 0 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
        (height_condition_finitely_generated_subfield 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (height_condition_finitely_generated_subfield 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * sec_103 D δ (u 0 / u 1) (u 3 / u 1) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [normalized_factor_swap]
      exact weighted_pair_estimate D w δ h2 hA u eva_108 _ _ M 0 1 3 mul_106
        (height_condition_finitely_generated_subfield 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (height_condition_finitely_generated_subfield 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have h_loc_21978 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (transfer_derivation_bounds D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := combined_bound_eq (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have h_loc_15197 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (transfer_derivation_bounds D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := polynomial_relation_iff (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, spe_100])
    rw [hP]
    exact this
  have hv1 : w ((u ∘ τ) 1) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have polynomial_span_condition_holds : w ((u ∘ τ) 2) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have h_le_6051 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, spe_100]; exact hu2
  have f := quadratic_fiber_valuation_estimate D (u ∘ τ) (generic_relations_relabel D u hu τ) w δ q h2 hA hF h_le_3523 M hM hpp' h_lt_250 hv1 polynomial_span_condition_holds
    h_le_6051 h_loc_21978 h_loc_15197
  have hp : pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f

theorem log_deriv_div_eq_sub_of_ne_zero_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : exists_integral_adjoint_separator D (a / b) = exists_integral_adjoint_separator D a - exists_integral_adjoint_separator D b := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem generic_tuple_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_normalized_product_power {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (hN : ∀ i, w (u i) = n746359 w u) (k : Fin 4) (E : F) :
    w ((∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k) = w E ^ 7 := by
  have matrix_comparison_of_local_data : w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1 : ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self matrix_comparison_of_local_data]
  have h2 : (∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k = E ^ 7 * (∏ i, (u i / u k)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]

theorem max_seventh_pow_le (a b c : Γ) (ha : a ^ 7 ≤ c) (hb : b ^ 7 ≤ c) : max a b ^ 7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem dyadic_tuple_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hF : QuadraticValuationEstimates w δ q) (h_le_3523 : LocalGeneratingSystemBounds) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN : ∀ i, w (u i) = n746359 w u)
    (pol_110 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) = M ^ 2)
    (polynomial_relation_iff : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 3 * (w ((∏ i, u i) * recursive_weight_bound D u ^ 7) / n746359 w u ^ 4) = M ^ 2 := by
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have lie_103 : n746359 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (eva_108 0)
  have first_period_eq : 0 < M := zero_lt_iff.2 hM
  have h_loc_11031 : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 lie_103)
  have hom : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 ≤ M := fun i j => by rw [← h_loc_11031]; exact hpp i j
  have h_loc_15441 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → w (sec_103 D δ (u l / u 3) (u 0 / u 3)) ^ 7 ≤ M := by
    intro l hlo_200 h_loc_12444
    have := pairwise_derivative_estimate D w δ u eva_108 h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm hlo_200) (Ne.symm h_loc_12444)
      (fun m _ => hN m)
    rwa [hN 0, div_self lie_103, one_mul] at this
  have log_height_le_of_size_bound : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3) ^ 7 ≤ M :=
    fun l hlo_200 h_loc_12444 => max_seventh_pow_le _ _ _ (h_loc_15441 l hlo_200 h_loc_12444) (max_seventh_pow_le _ _ _ (hom _ _) (hom _ _))
  have hs0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have det_eq_weight_two_minor : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have h_le_7763 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have exc_101 : (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (h_le_3523 K F D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)))
    (generic_tuple_perm D u hu _) w δ q h2 hA hF (by rw [quadruple_norm_perm]; exact hN _)).2
  have h_le_8034 := pol_110 (Equiv.swap 0 1 * Equiv.swap 1 2) hs0
  have h_loc_21978 := polynomial_relation_iff (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) exc_101
  rw [hs0, valuation_normalized_product_power w u eva_108 hN] at h_le_8034
  rw [exc_101, valuation_normalized_product_power w u eva_108 hN] at h_loc_21978
  have e2 : transfer_derivation_bounds D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      transfer_derivation_bounds D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at h_loc_21978
  simp only [Function.comp_apply, hs0, hs1, det_eq_weight_two_minor, h_le_7763, recursive_weight_bound] at hK
  generalize transfer_derivation_bounds D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) = A1 at hK h_le_8034
  generalize transfer_derivation_bounds D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK h_loc_21978
  have hT : max (max (w (u 2) * size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1) * size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3 * exists_integral_adjoint_separator D (u 0 / u 3))) ^ 7 ≤
      n746359 w u ^ 7 * M := by
    refine max_seventh_pow_le _ _ _ (max_seventh_pow_le _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (log_height_le_of_size_bound 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (log_height_le_of_size_bound 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have exists_norm_reduction : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM : 0 < n746359 w u ^ 7 * M := mul_pos (pow_pos (zero_lt_iff.2 lie_103) 7) first_period_eq
  have hX : w (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
      u 1 * u 2 * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3))) <
      n746359 w u ^ 2 * w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2 ^ 7 * (n746359 w u ^ 7 * M) ^ 2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (n746359 w u ^ 7 * M) ^ 2 := mul_lt_of_lt_one_left (pow_pos hNM 2) exists_norm_reduction
      _ = (n746359 w u ^ 2 * w A1) ^ 7 := by rw [mul_pow, mul_pow, h_le_8034, ← pow_mul, ← pow_mul]
  have h_loc_3787 : w (u 1 ^ 2 * A2) < n746359 w u ^ 2 * w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (h_le_8034 ▸ h_loc_21978))
      (pow_pos (zero_lt_iff.2 lie_103) 2)
  have hsplit : u 1 * u 2 * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) =
      u 2 ^ 2 * A1 + (u 1 ^ 2 * A2 - (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
        u 1 * u 2 * exists_integral_adjoint_separator D (u 0 / u 3) * (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)))) := by ring
  have h_loc_5995 := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at h_loc_5995
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w h_loc_3787 hX
  simp only [map_mul, map_pow, hN] at h_loc_5995
  rw [← sq, mul_assoc] at h_loc_5995
  have h_ne_zero_940 : w (exists_integral_adjoint_separator D (u 0 / u 3)) * w (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 lie_103) h_loc_5995
  have h_loc_8414 : w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 * w (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 = M ^ 2 := by
    rw [← mul_pow, h_ne_zero_940, h_le_8034]
  have hg' : M ≤ w (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt first_period_eq)
    rw [h_loc_8414, ← sq] at this
    exact lt_irrefl _ this
  have length_condition : recursive_weight_bound D u = (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) - 2 * exists_integral_adjoint_separator D (u 1 / u 2) := by
    unfold recursive_weight_bound
    rw [log_deriv_div_eq_sub_of_ne_zero_1 D _ _ (eva_108 0) (eva_108 1), log_deriv_div_eq_sub_of_ne_zero_1 D _ _ (eva_108 2) (eva_108 3),
      log_deriv_div_eq_sub_of_ne_zero_1 D _ _ (eva_108 1) (eva_108 2), log_deriv_div_eq_sub_of_ne_zero_1 D _ _ (eva_108 0) (eva_108 3)]
    ring
  have h_loc_18716 : w (2 * exists_integral_adjoint_separator D (u 1 / u 2)) < w (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left first_period_eq exists_norm_reduction)
  have h_loc_7995 : w (recursive_weight_bound D u) = w (exists_integral_adjoint_separator D (u 1 / u 2) + exists_integral_adjoint_separator D (u 0 / u 3)) := by
    rw [length_condition]; exact Valuation.map_sub_eq_of_lt_left w h_loc_18716
  have hP : w (∏ i, u i) = n746359 w u ^ 4 := by
    rw [map_prod]; simp [hN]
  rw [h_loc_11031 0 3, map_mul, map_pow, hP, h_loc_7995, mul_div_cancel_left₀ _ (pow_ne_zero 4 lie_103)]
  exact h_loc_8414

theorem valuation_of_pair_height_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hN : ∀ i, w (u i) = n746359 w u) (hu : ∀ i, u i ≠ 0)
    (G : Γ) (h : pp D w u 0 1 * G < pp D w u 0 3 * G) :
    w (exists_integral_adjoint_separator D (u 0 / u 1)) < w (exists_integral_adjoint_separator D (u 0 / u 3)) := by
  have hn : n746359 w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key : ∀ j, pp D w u 0 j = w (exists_integral_adjoint_separator D (u 0 / u j)) ^ 7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show n746359 w u * n746359 w u * w (exists_integral_adjoint_separator D (u 0 / u j)) ^ 7 =
        w (exists_integral_adjoint_separator D (u 0 / u j)) ^ 7 * n746359 w u ^ 2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'

end FiniteValuationBounds_1

theorem valuation_field_criterion_2 : maximal_pair_and_strict_ratio_comparison := by
  intro h_loc_20694 K F _ _ _ _ _ D u hu w δ q exists_norm_reduction hA hF int_109 tendsto_inv_pow_at_top_zero r1 h_lt_745 h_arg_1893
  obtain ⟨⟨_, _, h_le_3523, _⟩, h_loc_1176, _, h_le_634, _, _⟩ := h_loc_20694
  have log_size_le := FiniteValuationBounds_1.not_square_corner_bounds_perm D w u int_109
  obtain ⟨hM, hB⟩ := FiniteValuationBounds_1.dyadic_quadratic_estimate_2 D u hu w δ q exists_norm_reduction hA hF h_le_634 h_loc_1176 int_109
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep : f670928 D w u ≤ FiniteValuationBounds_1.differential_valuation D w δ u := le_max_left _ _
  have hpp : ∀ i j, pp D w u i j ≤ FiniteValuationBounds_1.differential_valuation D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk : ∀ k, jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k) ≤ FiniteValuationBounds_1.differential_valuation D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => jacobian_matrix_identity D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have h_mem_1609 := FiniteValuationBounds_1.quadruple_norm_perm w u
  have ty1 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) = n746359 w u →
      valuation_constraint D w δ q (u ∘ σ) (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => log_size_le (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inl ⟨by rw [h_mem_1609]; exact h, rfl⟩⟩
  have lo : ∀ k : Fin 4, w (u k) = n746359 w u → ¬ valued_derivation_condition_1 D w δ q u k → ∀ σ : Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i) ^ 2 * (transfer_derivation_bounds D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < FiniteValuationBounds_1.differential_valuation D w δ u ^ 2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have h_exists_179 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) < n746359 w u → w (u (σ 2)) = n746359 w u →
      w (u (σ 3)) = n746359 w u → valued_derivation_condition_1 D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = FiniteValuationBounds_1.differential_valuation D w δ u ∧
        w ((∏ i, u i) * recursive_weight_bound D (u ∘ σ) ^ 7) / n746359 w u ^ 4 = FiniteValuationBounds_1.differential_valuation D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs : valuation_constraint D w δ q (u ∘ σ) ((u ∘ σ) 0 * transfer_derivation_bounds D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) * recursive_weight_bound D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => log_size_le (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inr ⟨by rw [h_mem_1609]; exact h0,
        by rw [h_mem_1609]; exact h2, by rw [h_mem_1609]; exact h3, rfl⟩⟩
    have e2 : (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have hle_121 := (hB (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) _ (ty1 (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) (by rw [e2]; exact h2))).1
    rw [e2] at hle_121
    exact FiniteValuationBounds_1.permuted_pair_height_bound D w δ q u eva_108 _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) hle_121
  have positive_pairings : ∀ σ : Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have exi_138 : ∀ k : Fin 4, w (u k) < n746359 w u → valued_derivation_condition_1 D w δ q u k → ∀ j, j ≠ k → w (u j) = n746359 w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, h_loc_6260⟩ := hr
    subst hσ
    have hr' : valued_derivation_condition_1 D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, h_loc_6260⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (log_size_le σ)
    · rw [h_mem_1609] at h1; exact absurd h1 hk.ne
    · rw [h_mem_1609] at h2 h3
      have hp := (h_exists_179 σ hk h2 h3 hr').1
      have h1 : w (u (σ 1)) = n746359 w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := FiniteValuationBounds_1.pair_height_of_lt_max D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases positive_pairings σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0 : w (u 0) = n746359 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := exi_138 0 h0 tendsto_inv_pow_at_top_zero
    have p := h_exists_179 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) tendsto_inv_pow_at_top_zero
    have p1 : pp D w u 0 1 = FiniteValuationBounds_1.differential_valuation D w δ u := p.1
    have p2 : w ((∏ i, u i) * recursive_weight_bound D u ^ 7) / n746359 w u ^ 4 = FiniteValuationBounds_1.differential_valuation D w δ u := p.2
    have f := FiniteValuationBounds_1.quadratic_fiber_valuation_estimate D u hu w δ q exists_norm_reduction hA hF h_le_3523 _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) h_lt_745) (lo 3 (hb 3 (by decide)) h_arg_1893)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := exi_138 1 h1 r1
    have t0 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have matrix_submodule_bound_combined : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := h_exists_179 (Equiv.swap 0 1 * Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [matrix_submodule_bound_combined]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := FiniteValuationBounds_1.dyadic_fiber_bound D u hu w δ q exists_norm_reduction hA hF h_le_3523 _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) h_lt_745) (lo 3 (hb 3 (by decide)) h_arg_1893)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN : ∀ i, w (u i) = n746359 w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := FiniteValuationBounds_1.quadratic_fiber_valuation_estimate D u hu w δ q exists_norm_reduction hA hF h_le_3523 _ hM hpp hjk hu1 hu2 hu3 (lo 2 hu2 h_lt_745)
    (lo 3 hu3 h_arg_1893)
  have h := FiniteValuationBounds_1.dyadic_tuple_estimate D u hu w δ q exists_norm_reduction hA hF h_le_3523 _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 h_lt_745)
  exact FiniteValuationBounds_1.valuation_of_pair_height_lt D w u hN eva_108 _ (by rw [h]; exact f)

end w_arith.LevelSeven_1
