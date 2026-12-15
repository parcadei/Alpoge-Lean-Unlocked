import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace polynomial_valuation_condition_holds_8

def ArithmeticCompatibility (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ sum_109 γ

theorem order_coe_eq_neg_snd (a : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [sum_109]

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, order_coe_eq_neg_snd, order_coe_eq_neg_snd, order_coe_eq_neg_snd, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, order_coe_eq_neg_snd]; simp

theorem sum_104 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = -sum_109 x := by
  have h := mul_103 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one_of_is_big_o] at h; linarith

theorem sum_compl_coordinates_map_div {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x / y) = sum_109 x - sum_109 y := by
  rw [div_eq_mul_inv, mul_103 hx (inv_ne_zero hy), sum_104 hy]; ring

theorem sum_compl_coordinates_pow {x : Γ} (hx : x ≠ 0) (k : ℕ) : sum_109 (x ^ k) = k * sum_109 x := by
  induction k with
  | zero => simp [order_one_of_is_big_o]
  | succ k ih => rw [pow_succ, mul_103 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem order_antitone_of_log_eq_1 {x y : Γ} (hx : x ≠ 0) (hl : eta_100 x = eta_100 y) (h : x ≤ y) : sum_109 y ≤ sum_109 x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [order_coe_eq_neg_snd, order_coe_eq_neg_snd]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [eta_100] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem ArithmeticCompatibility.mul {b c : ℤ} {x y : Γ} (hx : ArithmeticCompatibility b x) (hy : ArithmeticCompatibility c y) : ArithmeticCompatibility (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [mul_103 h0 h1]; omega

theorem ArithmeticCompatibility.pow {b : ℤ} {x : Γ} (hx : ArithmeticCompatibility b x) (k : ℕ) : ArithmeticCompatibility (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [order_one_of_is_big_o]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [sum_compl_coordinates_pow h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem ArithmeticCompatibility.hol_100 {b c : ℤ} {x y : Γ} (hx : ArithmeticCompatibility b x) (hy : y ≠ 0) (hc : sum_109 y ≤ c) :
    ArithmeticCompatibility (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [sum_compl_coordinates_map_div h0 hy]; omega

theorem ArithmeticCompatibility.max {b : ℤ} {x y : Γ} (hx : ArithmeticCompatibility b x) (hy : ArithmeticCompatibility b y) : ArithmeticCompatibility b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem ArithmeticCompatibility.mono {b c : ℤ} {x : Γ} (hx : ArithmeticCompatibility b x) (h : c ≤ b) : ArithmeticCompatibility c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem ArithmeticCompatibility.ana_100 {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, ArithmeticCompatibility b (f i)) :
    ArithmeticCompatibility b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem ArithmeticCompatibility.hei_100 {b : ℤ} {x y : Γ} (hl : eta_100 x = eta_100 y) (h : x ≤ y) (hy : ArithmeticCompatibility b y) : ArithmeticCompatibility b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := order_antitone_of_log_eq_1 hx hl h; omega

theorem multiplier_one : eta_100 (1 : Γ) = 0 := by
  unfold eta_100; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem ArithmeticCompatibility.add (wed_100 : ∀ g, eta_100 (v g) = 0) {b : ℤ} {x y : F} (hx : ArithmeticCompatibility b (v x)) (hy : ArithmeticCompatibility b (v y)) :
    ArithmeticCompatibility b (v (x + y)) := by
  have hm : eta_100 (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, wed_100]
  exact ArithmeticCompatibility.hei_100 (by rw [wed_100, hm]) (v.map_add x y) (ArithmeticCompatibility.max hx hy)

theorem ArithmeticCompatibility.exi_106 {b : ℤ} {x : F} (hx : ArithmeticCompatibility b (v x)) : ArithmeticCompatibility b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem ArithmeticCompatibility.fg_adjoin_and_is_transcendence_basis (wed_100 : ∀ g, eta_100 (v g) = 0) {b : ℤ} {x y : F} (hx : ArithmeticCompatibility b (v x)) (hy : ArithmeticCompatibility b (v y)) :
    ArithmeticCompatibility b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact ArithmeticCompatibility.add v wed_100 hx (ArithmeticCompatibility.exi_106 v hy)

theorem ArithmeticCompatibility.self (x : Γ) : ArithmeticCompatibility (sum_109 x) x := Or.inr le_rfl

theorem order_nonneg_of_value_le_one (wed_100 : ∀ g, eta_100 (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) : 0 ≤ sum_109 (v x) := by
  have := order_antitone_of_log_eq_1 ((v.ne_zero_iff).mpr hx) (by rw [wed_100, multiplier_one]) h
  rw [order_one_of_is_big_o] at this; exact this

theorem order_valuation_mul_1 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (v (x * y)) = sum_109 (v x) + sum_109 (v y) := by
  rw [v.map_mul, mul_103 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem valuation_order_div_1 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (v (x / y)) = sum_109 (v x) - sum_109 (v y) := by
  rw [v.map_div, sum_compl_coordinates_map_div ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem log_derivative_order_bound (hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → n ≤ sum_109 (v (D g))) ∧
    n - e ≤ sum_109 (v (D g)) - sum_109 (v g)) {x : F} (hx : x ≠ 0) :
    ArithmeticCompatibility (n - min e (max (sum_109 (v x)) (-sum_109 (v x)))) (v (exists_integral_adjoint_separator D x)) := by
  by_cases h0 : D x = 0; · left; simp [exists_integral_adjoint_separator, h0]
  right
  have hom : sum_109 (v (exists_integral_adjoint_separator D x)) = sum_109 (v (D x)) - sum_109 (v x) := valuation_order_div_1 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (sum_109 (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have h_loc_20039 : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have h_integrable_35 : D x⁻¹ ≠ 0 := by rw [h_loc_20039]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have h_loc_18471 : sum_109 (v x⁻¹) = -sum_109 (v x) := by
      rw [v.map_inv, sum_104 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ h_integrable_35).1 (by omega)
    rw [h_loc_20039, Valuation.map_neg, v.map_div, v.map_pow,
      sum_compl_coordinates_map_div ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      sum_compl_coordinates_pow ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def permuted_coordinate_valuation_gap (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem log_deriv_bound_of_nonexpanding (wed_100 : ∀ g, eta_100 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    ArithmeticCompatibility 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [valuation_order_div_1 v h0 hg]
  have := order_antitone_of_log_eq_1 ((v.ne_zero_iff).mpr h0) (by rw [wed_100, wed_100]) (hδ g); omega

theorem deriv_order_estimate (wed_100 : ∀ g, eta_100 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → n ≤ sum_109 (v (D g))) ∧ n - e ≤ sum_109 (v (D g)) - sum_109 (v g))
    (h2 : (2 : F) ≠ 0) (sum_compl_eq_zero : sum_109 (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    ArithmeticCompatibility (min (permuted_coordinate_valuation_gap n e (sum_109 (v g))) (permuted_coordinate_valuation_gap n e (sum_109 (v h)))) (v (sec_103 D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g := by
    simp only [symbol, exists_integral_adjoint_separator]; field_simp
  have a1 : ArithmeticCompatibility (permuted_coordinate_valuation_gap n e (sum_109 (v h))) (v (δ g / g * exists_integral_adjoint_separator D h)) := by
    rw [v.map_mul]; simpa [permuted_coordinate_valuation_gap] using ArithmeticCompatibility.mul (log_deriv_bound_of_nonexpanding v δ wed_100 hδ hg) (log_derivative_order_bound v D n e hD hh)
  have a2 : ArithmeticCompatibility (permuted_coordinate_valuation_gap n e (sum_109 (v g))) (v (δ h / h * exists_integral_adjoint_separator D g)) := by
    rw [v.map_mul]; simpa [permuted_coordinate_valuation_gap] using ArithmeticCompatibility.mul (log_deriv_bound_of_nonexpanding v δ wed_100 hδ hh) (log_derivative_order_bound v D n e hD hg)
  have a3 := ArithmeticCompatibility.fg_adjoin_and_is_transcendence_basis v wed_100 (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := ArithmeticCompatibility.hol_100 a3 ((v.ne_zero_iff).mpr h2) (le_of_eq sum_compl_eq_zero)
  rw [← v.map_div] at this; simpa [sec_103] using this

end J

section M
variable {F : Type} [Field F]

theorem get_mem_bounded_indices (L : List F) (p : Fin L.length) : L.get p ∈ bounded_multi_indices 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem one_mem_bounded_multi_indices (L : List F) : (1 : F) ∈ bounded_multi_indices 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem quotient_mem_bounded_indices (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ bounded_multi_indices 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem mem_bounded_multi_indices_of_mem {L : List F} {x : F} (hx : x ∈ L) : x ∈ bounded_multi_indices 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact get_mem_bounded_indices L p

theorem div_mem_bounded_indices_1 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ bounded_multi_indices 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact one_mem_bounded_multi_indices L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact quotient_mem_bounded_indices L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem mem_adjoin_and_derivation (i : Fin 4) : u i ∈ exists_finite_bihomogeneous_relations D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem pair_sum_mem_test_set (i j : Fin 4) : u i + u j ∈ exists_finite_bihomogeneous_relations D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem adjoint_mem (i j : Fin 4) : exists_integral_adjoint_separator D (u i / u j) ∈ exists_finite_bihomogeneous_relations D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem automorphy_factor_mem_1 (i j k : Fin 4) : sec_103 D δ (u i / u k) (u j / u k) ∈ exists_finite_bihomogeneous_relations D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem distinguished_element_mem (i : Fin 3) : distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ∈ exists_finite_bihomogeneous_relations D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure Num_100 (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  wed_100 : ∀ g, eta_100 (v g) = 0
  exists_local_modular_solution : Com_101 D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ sum_109 (v g) → n ≤ sum_109 (v (D g))) ∧ n - e ≤ sum_109 (v (D g)) - sum_109 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  sum_compl_eq_zero : sum_109 (v 2) = 0
  t1 : ∀ i, sum_109 (w (u i)) = sum_109 (v (u i))
  t2 : ∀ i j, sum_109 (w (u i + u j)) = sum_109 (v (u i + u j))
  matrix_submodule_bound_combined : ∀ i j, sum_109 (w (exists_integral_adjoint_separator D (u i / u j))) = sum_109 (v (exists_integral_adjoint_separator D (u i / u j)))
  integral_base_of_positive_level : ∀ i j k, sum_109 (w (sec_103 D δ (u i / u k) (u j / u k))) = sum_109 (v (sec_103 D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  deformed_anticommutator : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : sum_109 (n746359 w u) = m0
  ord : ∀ i, sum_109 (v (u i)) - m0 = 0 ∨ a ≤ sum_109 (v (u i)) - m0

theorem valuation_quadruple_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem generic_fiberwise_relations_comp_perm {D : Derivation K F F} {u : Fin 4 → F} (h : Com_101 D u) (σ : Perm (Fin 4)) :
    Com_101 D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  mat_109 := by
    obtain ⟨i, j, hij⟩ := h.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem Num_100.exists_perm_iff_constant_on_classes {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : Num_100 v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    Num_100 v w D δ n e a m0 (u ∘ σ) where
  wed_100 := h.wed_100
  exists_local_modular_solution := generic_fiberwise_relations_comp_perm h.exists_local_modular_solution σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  sum_compl_eq_zero := h.sum_compl_eq_zero
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  matrix_submodule_bound_combined i j := h.matrix_submodule_bound_combined (σ i) (σ j)
  integral_base_of_positive_level i j k := h.integral_base_of_positive_level (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  deformed_anticommutator i j k := h.deformed_anticommutator (σ i) (σ j) (σ k)
  hnA := by rw [valuation_quadruple_perm]; exact h.hnA
  ord i := h.ord (σ i)

theorem ArithmeticCompatibility.trdeg_of_independent_coordinate_polynomials {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : sum_109 (w x) = sum_109 (v x)) (h : ArithmeticCompatibility b (v x)) :
    ArithmeticCompatibility b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem Num_100.window_norm_ne_zero (h : Num_100 v w D δ n e a m0 u) : n746359 w u ≠ 0 := by
  have : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.exists_local_modular_solution.ne 0))) this)

theorem Num_100.exists_bounded_local_ideal_expansion (h : Num_100 v w D δ n e a m0 u) : ∃ j, sum_109 (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold PolyValuations.n746359; rw [hj]

theorem Num_100.localized_indicator_weight_sub_eq (h : Num_100 v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ sum_109 (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem Num_100.min_ord_le_ord_add (h : Num_100 v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (sum_109 (v x)) (sum_109 (v y)) ≤ sum_109 (v (x + y)) := by
  have := ArithmeticCompatibility.add v h.wed_100 ((ArithmeticCompatibility.self (v x)).mono (min_le_left _ _))
    ((ArithmeticCompatibility.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem Num_100.order_add_ge_min (h : Num_100 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (sum_109 (v (u i))) (sum_109 (v (u j))) ≤ sum_109 (v (u i + u j)) :=
  h.min_ord_le_ord_add (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j) (h.exists_local_modular_solution.off i j hij)

theorem Num_100.exi_200 (h : Num_100 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (sum_109 (v (u i + u j))) (sum_109 (v (u j))) ≤ sum_109 (v (u i)) := by
  have := h.min_ord_le_ord_add (h.exists_local_modular_solution.off i j hij) (neg_ne_zero.mpr (h.exists_local_modular_solution.ne j)) (by simpa using h.exists_local_modular_solution.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem Num_100.adj_100 (h : Num_100 v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.exists_local_modular_solution.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem Num_100.prime_power_modulus_comparison (h : Num_100 v w D δ n e a m0 u) :
    ¬ (0 < sum_109 (v (u 0)) - m0 ∧ 0 < sum_109 (v (u 1)) - m0 ∧ 0 < sum_109 (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.exists_local_modular_solution.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < sum_109 (v (u i)) - m0 → ArithmeticCompatibility (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := ArithmeticCompatibility.exi_106 v (ArithmeticCompatibility.add v h.wed_100 (ArithmeticCompatibility.add v h.wed_100 (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.exists_local_modular_solution.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.exists_bounded_local_ideal_expansion
  have := h.localized_indicator_weight_sub_eq 0; have := h.localized_indicator_weight_sub_eq 1; have := h.localized_indicator_weight_sub_eq 2; have := h.localized_indicator_weight_sub_eq 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem Num_100.ord_max_pow_le (h : Num_100 v w D δ n e a m0 u) (k : ℕ) : sum_109 (n746359 w u ^ k) ≤ k * m0 := by
  rw [sum_compl_coordinates_pow h.window_norm_ne_zero, h.hnA]

theorem Num_100.coordinate_arithmetic_compatibility (h : Num_100 v w D δ n e a m0 u) (i : Fin 4) : ArithmeticCompatibility (sum_109 (v (u i))) (w (u i)) := by
  have := ArithmeticCompatibility.self (w (u i)); rwa [h.t1] at this

theorem Num_100.log_deriv_ratio_order_bound (h : Num_100 v w D δ n e a m0 u) (i j : Fin 4) :
    ArithmeticCompatibility (permuted_coordinate_valuation_gap n e (sum_109 (v (u i)) - sum_109 (v (u j)))) (w (exists_integral_adjoint_separator D (u i / u j))) := by
  refine ArithmeticCompatibility.trdeg_of_independent_coordinate_polynomials (h.matrix_submodule_bound_combined i j) ?_
  have := log_derivative_order_bound v D n e h.hD (div_ne_zero (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j))
  rwa [valuation_order_div_1 v (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j)] at this

theorem Num_100.pp (h : Num_100 v w D δ n e a m0 u) (i j : Fin 4) :
    ArithmeticCompatibility (7 * n + min (a - 7 * e) 0) (LevelSeven_1.pp D w u i j) := by
  unfold LevelSeven_1.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (ArithmeticCompatibility.hol_100 (((h.coordinate_arithmetic_compatibility i).mul (h.coordinate_arithmetic_compatibility j)).mul ((h.log_deriv_ratio_order_bound i j).pow 7)) (pow_ne_zero 2 h.window_norm_ne_zero)
    (h.ord_max_pow_le 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [permuted_coordinate_valuation_gap]; push_cast; omega

theorem Num_100.f670928 (h : Num_100 v w D δ n e a m0 u) : ArithmeticCompatibility (7 * n + min (a - 7 * e) 0) (LevelSeven_1.f670928 D w u) :=
  ArithmeticCompatibility.ana_100 fun c => h.pp c.1 c.2

theorem Num_100.o153732 (h : Num_100 v w D δ n e a m0 u) : ArithmeticCompatibility (7 * n + min (a - 7 * e) 0) (LevelSeven_1.o153732 D w u) :=
  ArithmeticCompatibility.max (h.pp 0 1) (h.pp 2 3)

theorem Num_100.pair_sup_ne_zero (h : Num_100 v w D δ n e a m0 u) : LevelSeven_1.f670928 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.exists_local_modular_solution.mat_109
  have hp : LevelSeven_1.pp D w u i j ≠ 0 := by
    unfold LevelSeven_1.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.window_norm_ne_zero)
    exact mul_ne_zero (mul_ne_zero (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j))))
  have : LevelSeven_1.pp D w u i j ≤ LevelSeven_1.f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => LevelSeven_1.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem Num_100.ord_prod_coordinates (h : Num_100 v w D δ n e a m0 u) :
    ArithmeticCompatibility (sum_109 (v (u 0)) + sum_109 (v (u 1)) + sum_109 (v (u 2)) + sum_109 (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.coordinate_arithmetic_compatibility 0).mul (h.coordinate_arithmetic_compatibility 1)).mul (h.coordinate_arithmetic_compatibility 2)).mul (h.coordinate_arithmetic_compatibility 3)

theorem Num_100.automorphy_ratio_order_bound (h : Num_100 v w D δ n e a m0 u) (i j k : Fin 4) :
    ArithmeticCompatibility (min (permuted_coordinate_valuation_gap n e (sum_109 (v (u i)) - sum_109 (v (u k)))) (permuted_coordinate_valuation_gap n e (sum_109 (v (u j)) - sum_109 (v (u k)))))
      (w (sec_103 D δ (u i / u k) (u j / u k))) := by
  refine ArithmeticCompatibility.trdeg_of_independent_coordinate_polynomials (h.integral_base_of_positive_level i j k) ?_
  have := deriv_order_estimate v D δ n e h.wed_100 h.hδ h.hD h.h2 h.sum_compl_eq_zero (div_ne_zero (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne k))
    (div_ne_zero (h.exists_local_modular_solution.ne j) (h.exists_local_modular_solution.ne k))
  rwa [valuation_order_div_1 v (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne k), valuation_order_div_1 v (h.exists_local_modular_solution.ne j) (h.exists_local_modular_solution.ne k)] at this

theorem Num_100.jacobian_matrix_identity (h : Num_100 v w D δ n e a m0 u) :
    ArithmeticCompatibility (7 * n + min (a - 7 * e) 0) (LevelSeven_1.jacobian_matrix_identity D w δ u) := by
  unfold LevelSeven_1.jacobian_matrix_identity
  rw [w.map_mul, w.map_pow]
  refine (ArithmeticCompatibility.hol_100 (h.ord_prod_coordinates.mul ((h.automorphy_ratio_order_bound 1 2 3).pow 7)) (pow_ne_zero 4 h.window_norm_ne_zero) (h.ord_max_pow_le 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.localized_indicator_weight_sub_eq 0; have := h.localized_indicator_weight_sub_eq 1; have := h.localized_indicator_weight_sub_eq 2; have := h.localized_indicator_weight_sub_eq 3
  simp only [permuted_coordinate_valuation_gap]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem Num_100.ord_max_eq_min (h : Num_100 v w D δ n e a m0 u) (i j : Fin 4) :
    sum_109 (Max.max (w (u i)) (w (u j))) = min (sum_109 (v (u i))) (sum_109 (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → sum_109 (v (u j)) ≤ sum_109 (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.exists_local_modular_solution.ne j)))]; exact hle
    have := order_nonneg_of_value_le_one v h.wed_100 (div_ne_zero (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j)) (h.x1 i j h1)
    rw [valuation_order_div_1 v (h.exists_local_modular_solution.ne i) (h.exists_local_modular_solution.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem Num_100.scaled_from_cols_weight_le (h : Num_100 v w D δ n e a m0 u) : scaled_from_cols_weight_le w u ≠ 0 ∧ 0 ≤ sum_109 (scaled_from_cols_weight_le w u) ∧
    sum_109 (scaled_from_cols_weight_le w u) ≤ sum_109 (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.exists_local_modular_solution.ne _)
  have s1 := h.order_add_ge_min (i := 0) (j := 1) (by decide)
  have s2 := h.order_add_ge_min (i := 2) (j := 3) (by decide)
  have h_mem_1088 : sum_109 (v (u 0 + u 1)) = sum_109 (v (u 2 + u 3)) := by rw [h.adj_100, Valuation.map_neg]
  have := h.localized_indicator_weight_sub_eq 0; have := h.localized_indicator_weight_sub_eq 1; have := h.localized_indicator_weight_sub_eq 2; have := h.localized_indicator_weight_sub_eq 3
  unfold PolyValuations.scaled_from_cols_weight_le
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.window_norm_ne_zero, ?_⟩
    rw [sum_compl_coordinates_map_div (hm 0 1) h.window_norm_ne_zero, h.ord_max_eq_min, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.window_norm_ne_zero, ?_⟩
    rw [sum_compl_coordinates_map_div (hm 2 3) h.window_norm_ne_zero, h.ord_max_eq_min, h.hnA]; omega

theorem Num_100.mab_100 (h : Num_100 v w D δ n e a m0 u) (hN : SquareCornerBounds D w u)
    (hj : sum_109 (w (distinguished_field_element_5 D δ u)) = sum_109 (v (distinguished_field_element_5 D δ u))) :
    ArithmeticCompatibility (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7) * n746359 w u ^ 3) := by
  have hei_103 : u 0 + u 1 ≠ 0 := h.exists_local_modular_solution.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → sum_109 (v (u k)) ≤ sum_109 (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.exists_local_modular_solution.ne k)))]
      exact le_of_lt hk
    have := order_nonneg_of_value_le_one v h.wed_100 (div_ne_zero hei_103 (h.exists_local_modular_solution.ne k)) (h.deformed_anticommutator 0 1 k h1)
    rw [valuation_order_div_1 v hei_103 (h.exists_local_modular_solution.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have curve_point_vanishing_of_fiber_hypotheses := cr 3 hN.2.2
  have h_ne_41 : ArithmeticCompatibility (sum_109 (v (u 0 + u 1)) + min (permuted_coordinate_valuation_gap n e (sum_109 (v (u 1)) - sum_109 (v (u 3))))
      (permuted_coordinate_valuation_gap n e (sum_109 (v (u 0 + u 1)) - sum_109 (v (u 3)))) - (sum_109 (v (u 1)) + sum_109 (v (u 3))))
      (v (distinguished_field_element_5 D δ u)) := by
    have := deriv_order_estimate v D δ n e h.wed_100 h.hδ h.hD h.h2 h.sum_compl_eq_zero (div_ne_zero (h.exists_local_modular_solution.ne 1) (h.exists_local_modular_solution.ne 3))
      (div_ne_zero hei_103 (h.exists_local_modular_solution.ne 3))
    rw [valuation_order_div_1 v (h.exists_local_modular_solution.ne 1) (h.exists_local_modular_solution.ne 3), valuation_order_div_1 v hei_103 (h.exists_local_modular_solution.ne 3)] at this
    have hd := ArithmeticCompatibility.hol_100 ((ArithmeticCompatibility.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.exists_local_modular_solution.ne 1) (h.exists_local_modular_solution.ne 3)))
      (le_of_eq (order_valuation_mul_1 v (h.exists_local_modular_solution.ne 1) (h.exists_local_modular_solution.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [distinguished_field_element_5] using hd
  have hw := ArithmeticCompatibility.trdeg_of_independent_coordinate_polynomials hj h_ne_41
  rw [w.map_mul, w.map_pow]
  refine ((h.ord_prod_coordinates.mul (hw.pow 7)).mul (ArithmeticCompatibility.self (n746359 w u ^ 3))).mono ?_
  rw [sum_compl_coordinates_pow h.window_norm_ne_zero, h.hnA]
  have t := h.exi_200 (i := 0) (j := 1) (by decide)
  have s := h.order_add_ge_min (i := 0) (j := 1) (by decide)
  have exists_rational_intertwiner_of_weight_vanishing := h.prime_power_modulus_comparison
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.localized_indicator_weight_sub_eq 0; have := h.localized_indicator_weight_sub_eq 1; have := h.localized_indicator_weight_sub_eq 2; have := h.localized_indicator_weight_sub_eq 3
  simp only [permuted_coordinate_valuation_gap]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem pair_swap_eq_comp_swaps (x : Fin 4 → F) :
    exi_116 x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem Num_100.threshold_arithmetic_compatibility (h : Num_100 v w D δ n e a m0 u)
    (hj : SquareCornerBounds D w u → sum_109 (w (distinguished_field_element_5 D δ u)) = sum_109 (v (distinguished_field_element_5 D δ u)))
    (h_loc_13543 : Num_100 v w D δ n e a m0 (exi_116 u)) :
    ArithmeticCompatibility (7 * n + min (a - 7 * e) 0) (LevelSeven_1.valuation_threshold_1 D w δ u) := by
  unfold LevelSeven_1.valuation_threshold_1
  split_ifs with hN
  · exact h.mab_100 hN (hj hN)
  · exact h.jacobian_matrix_identity
  · exact h_loc_13543.jacobian_matrix_identity

theorem Num_100.scaled_arithmetic_compatibility (h : Num_100 v w D δ n e a m0 u)
    (hj : SquareCornerBounds D w u → sum_109 (w (distinguished_field_element_5 D δ u)) = sum_109 (v (distinguished_field_element_5 D δ u)))
    (h_loc_13543 : Num_100 v w D δ n e a m0 (exi_116 u)) :
    ArithmeticCompatibility (14 * (7 * n + min (a - 7 * e) 0)) (LevelSeven_1.strict_valuation_product_bounds D w δ u) ∧ LevelSeven_1.strict_valuation_product_bounds D w δ u ≠ 0 := by
  obtain ⟨trace_zero_matrix_eq_zero, semiconj_complexify_pow, polynomial_bound_property⟩ := h.scaled_from_cols_weight_le
  have hjs := h.threshold_arithmetic_compatibility hj h_loc_13543
  have hei_103 : u 0 + u 1 ≠ 0 := h.exists_local_modular_solution.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / n746359 w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr hei_103) h.window_norm_ne_zero
  have h_loc_5783 : sum_109 (w (u 0 + u 1) / n746359 w u) = sum_109 (v (u 0 + u 1)) - m0 := by
    rw [sum_compl_coordinates_map_div ((w.ne_zero_iff).mpr hei_103) h.window_norm_ne_zero, h.t2, h.hnA]
  have h_ne_zero_419 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * LevelSeven_1.f670928 D w u ^ 2 / PolyValuations.scaled_from_cols_weight_le w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.pair_sup_ne_zero))
      (pow_ne_zero _ trace_zero_matrix_eq_zero))
  have he := h.he; have ha := h.ha
  unfold LevelSeven_1.strict_valuation_product_bounds
  refine ⟨ArithmeticCompatibility.max (ArithmeticCompatibility.max ?_ ?_) (ArithmeticCompatibility.max ?_ ?_), ?_⟩
  · exact ((h.f670928.mul h.o153732).pow 7).mono (by push_cast; omega)
  · refine ((ArithmeticCompatibility.hol_100 (((ArithmeticCompatibility.self _).pow 7).mul (h.f670928.pow 2)) (pow_ne_zero 5 trace_zero_matrix_eq_zero)
      (le_of_eq (sum_compl_coordinates_pow trace_zero_matrix_eq_zero 5))).pow 7).mono ?_
    rw [h_loc_5783]; push_cast; omega
  · exact (((((ArithmeticCompatibility.self (PolyValuations.scaled_from_cols_weight_le w u)).mono semiconj_complexify_pow).mul h.f670928).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_419) (le_max_of_le_left (le_max_right _ _)))

theorem Num_100.arithmetic_compatibility_of_three_comparisons (h : Num_100 v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq t u) →
      sum_109 (w (distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq t u))) = sum_109 (v (distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq t u)))) :
    ArithmeticCompatibility (14 * (7 * n + min (a - 7 * e) 0)) (LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u) ∧ LevelSeven_1.arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold LevelSeven_1.arithmetic_compatibility_of_three_comparisons
  split_ifs with hz
  · have g : Num_100 v w D δ n e a m0 (mul_eq_map_inv_of_inv_eq hz.choose u) := h.exists_perm_iff_constant_on_classes _
    have ga : Num_100 v w D δ n e a m0 (exi_116 (mul_eq_map_inv_of_inv_eq hz.choose u)) := by
      rw [pair_swap_eq_comp_swaps]; exact g.exists_perm_iff_constant_on_classes _
    exact g.scaled_arithmetic_compatibility (hj _) ga
  · refine ⟨((ArithmeticCompatibility.max h.f670928 (ArithmeticCompatibility.ana_100 fun k => (h.exists_perm_iff_constant_on_classes (Equiv.swap 0 k)).jacobian_matrix_identity)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.pair_sup_ne_zero)
      (le_max_left _ _)))⟩

end R

end polynomial_valuation_condition_holds_8

theorem polynomial_valuation_condition_holds_8 : pol_112 := by
  intro K F _ _ _ _ _ D u hme_100 w δ v n e a hP he ha hD hδ h_loc_11950 h_le_1261
  have wed_100 : ∀ g, eta_100 (v g) = 0 := hP.1
  have hmem : ∀ g ∈ exists_finite_bihomogeneous_relations D δ u, sum_109 (w g) = sum_109 (v g) := fun g hg =>
    (h_le_1261 g (polynomial_valuation_condition_holds_8.mem_bounded_multi_indices_of_mem hg)).1
  have hx : ∀ x y, x ∈ exists_finite_bihomogeneous_relations D δ u → y ∈ exists_finite_bihomogeneous_relations D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (h_le_1261 _ (polynomial_valuation_condition_holds_8.div_mem_bounded_indices_1 hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have sum_compl_eq_zero : sum_109 (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨augmented_inverse_family, -, h_loc_11716⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨transform_germ_unique, -, h_ne_41⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, sum_109 (v (u augmented_inverse_family)) ≤ sum_109 (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u augmented_inverse_family) := by
      rw [← h_loc_11716]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u augmented_inverse_family) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (hme_100.ne augmented_inverse_family)))]; exact hle
    have := polynomial_valuation_condition_holds_8.order_nonneg_of_value_le_one v wed_100 (div_ne_zero (hme_100.ne i) (hme_100.ne augmented_inverse_family))
      (hx _ _ (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u i) (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u augmented_inverse_family) (hme_100.ne augmented_inverse_family) h1)
    rw [polynomial_valuation_condition_holds_8.valuation_order_div_1 v (hme_100.ne i) (hme_100.ne augmented_inverse_family)] at this; omega
  have lv : ∀ i, sum_109 (v (u transform_germ_unique)) ≤ sum_109 (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u transform_germ_unique) := by
      rw [← h_ne_41]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact polynomial_valuation_condition_holds_8.order_antitone_of_log_eq_1 ((v.ne_zero_iff).mpr (hme_100.ne i)) (by rw [wed_100, wed_100]) hle
  have h_loc_21909 : sum_109 (n746359 v u) = sum_109 (n746359 w u) := by
    unfold PolyValuations.n746359; rw [h_loc_11716, h_ne_41, hmem _ (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u augmented_inverse_family)]
    have := lw transform_germ_unique; have := lv augmented_inverse_family; omega
  have G : polynomial_valuation_condition_holds_8.Num_100 v w D δ n e a (sum_109 (n746359 w u)) u :=
    { wed_100 := wed_100, exists_local_modular_solution := hme_100, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, sum_compl_eq_zero := sum_compl_eq_zero
      t1 := fun i => hmem _ (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u i)
      t2 := fun i j => hmem _ (polynomial_valuation_condition_holds_8.pair_sum_mem_test_set D δ u i j)
      matrix_submodule_bound_combined := fun i j => hmem _ (polynomial_valuation_condition_holds_8.adjoint_mem D δ u i j)
      integral_base_of_positive_level := fun i j k => hmem _ (polynomial_valuation_condition_holds_8.automorphy_factor_mem_1 D δ u i j k)
      x1 := fun i j => hx _ _ (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u i) (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u j) (hme_100.ne j)
      deformed_anticommutator := fun i j k =>
        hx _ _ (polynomial_valuation_condition_holds_8.pair_sum_mem_test_set D δ u i j) (polynomial_valuation_condition_holds_8.mem_adjoin_and_derivation D δ u k) (hme_100.ne k)
      hnA := rfl
      ord := fun i => by have := h_loc_11950 i; unfold LevelSeven_1.valuation_pow_degree_le_of_total_degree_le at this; rwa [h_loc_21909] at this }
  obtain ⟨h1, h0⟩ := G.arithmetic_compatibility_of_three_comparisons (fun t _ => hmem _ (polynomial_valuation_condition_holds_8.distinguished_element_mem D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end w_arith.LevelSeven_1
