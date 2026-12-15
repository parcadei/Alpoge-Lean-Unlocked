import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField


namespace polynomial_valuation_condition_holds_8


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_lex_coordinates_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (eta_100 x) (-sum_109 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, eta_100, sum_109, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem mem_adjoin_root_of_map {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, eq_lex_coordinates_of_ne_zero hx⟩

theorem lex_real_part_of_pair (r : ℝ) (n : ℤ) : eta_100 (mk r n) = r := by
  simp [eta_100, mk]

theorem mem_level_of_galois_compatibility (r : ℝ) (n : ℤ) : sum_109 (mk r n) = -n := by
  simp [sum_109, mk]

theorem mk_ne_zero_1 (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem lex_le_iff_1 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem mk_lt_mk_iff_1 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem compatible_correspondences_mul (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem one_eq_mk_zero : (1 : Γ) = mk 0 0 := rfl

theorem mul_coordinates {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y ∧ sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨r, n, rfl⟩ := mem_adjoin_root_of_map hx
  obtain ⟨r', n', rfl⟩ := mem_adjoin_root_of_map hy
  rw [compatible_correspondences_mul]
  refine ⟨by simp [lex_real_part_of_pair], ?_⟩
  simp only [mem_level_of_galois_compatibility]
  ring

theorem lto_106 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ eta_100 x < eta_100 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := mem_adjoin_root_of_map hx
    obtain ⟨r', n', rfl⟩ := mem_adjoin_root_of_map hy
    simp only [lex_real_part_of_pair] at h
    exact mk_lt_mk_iff_1.mpr (Or.inl h)

theorem mem_valuation_subring_iff {x : Γ} (hx : x ≠ 0) (h : eta_100 x = 0) : x ≤ 1 ↔ 0 ≤ sum_109 x := by
  obtain ⟨r, n, rfl⟩ := mem_adjoin_root_of_map hx
  simp only [lex_real_part_of_pair] at h
  subst h
  rw [one_eq_mk_zero, lex_le_iff_1, mem_level_of_galois_compatibility]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure ResidueDerivationData {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  exists_complementary_rational_matrices : z ^ 8 = -1
  exists_local_modular_solution : Com_101 D a
  algebraic_parameter_condition : quartic_coordinate_condition K a
  place : Place_1 K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  coordinate_sum_and_unit_bound : ∀ g ∈ valuation_monomial_lt_comparison D δ a (algebraMap K F z), sum_109 (w g) = sum_109 (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def AnalyticLocalSection {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = tra_100 k (pro_100 ζ i a)

def local_coordinate_transfer_condition {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  sum_109 (w g) = sum_109 (u g) ∧ (u g ≤ 1 → 0 ≤ sum_109 (w g))

theorem exists_zero_factor_of_zpow_prod_eq_zero {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra eva_108
    exact zpow_ne_zero _ eva_108 hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem prod_zpow_single_eq_get {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem bounded_family_mul_inv {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ bounded_multi_indices 1 L) ∧ (1 : F) ∈ bounded_multi_indices 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ bounded_multi_indices N L → h ∈ bounded_multi_indices M L → g * h ∈ bounded_multi_indices (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ bounded_multi_indices N L → g⁻¹ ∈ bounded_multi_indices N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ bounded_multi_indices N L → g ∈ bounded_multi_indices M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (prod_zpow_single_eq_get L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, five_dimensional_bracket⟩ := exists_zero_factor_of_zpow_prod_eq_zero L e h1
          exact ⟨i, hi, Or.inl five_dimensional_bracket⟩
        · obtain ⟨i, hi, five_dimensional_bracket⟩ := exists_zero_factor_of_zpow_prod_eq_zero L f h1
          exact ⟨i, hi, Or.inr five_dimensional_bracket⟩
      obtain ⟨i, hi, five_dimensional_bracket⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases five_dimensional_bracket with five_dimensional_bracket | five_dimensional_bracket
        · have := he i
          have := Int.one_le_abs five_dimensional_bracket
          linarith
        · have := hf i
          have := Int.one_le_abs five_dimensional_bracket
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [prod_zpow_single_eq_get, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra eva_108
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ eva_108])))
          have eq_zero_of_rat_mul_integral : f i = 0 := by
            by_contra eva_108
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ eva_108])))
          rw [he0, eq_zero_of_rat_mul_integral]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem transform_quadruple_eq_perm {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, tra_100 k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [tra_100]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [tra_100, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [tra_100, exi_116, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [tra_100, Equiv.swap_apply_def]⟩

theorem projective_transform_eq_twisted_perm {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, pro_100 ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [pro_100]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [pro_100, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [pro_100, Equiv.swap_apply_def]⟩

theorem transform_quadruple_comp {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', tra_100 k (tra_100 k' x) = tra_100 k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [tra_100, exi_116] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [tra_100, exi_116] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [tra_100, exi_116] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [tra_100, exi_116] <;> done)

theorem transform_eighth_power_eq_1 {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    tra_100 k x 0 ^ 8 + tra_100 k x 3 ^ 8 = tra_100 k x 1 ^ 8 + tra_100 k x 2 ^ 8 := by
  fin_cases k <;> simp [tra_100, exi_116] <;>
    first | linear_combination h | linear_combination -h

theorem projective_transform_eighth_power_eq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    pro_100 ζ i a 0 ^ 8 + pro_100 ζ i a 3 ^ 8 = pro_100 ζ i a 1 ^ 8 + pro_100 ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [pro_100]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem analytic_section_transform_rules {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    AnalyticLocalSection a ζ a ∧ (∀ q, AnalyticLocalSection a ζ (exi_103 a ζ q)) ∧ (∀ b k, AnalyticLocalSection a ζ b → AnalyticLocalSection a ζ (tra_100 k b)) ∧
    (∀ b, AnalyticLocalSection a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, AnalyticLocalSection a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [tra_100, pro_100]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [exi_103, max_101, tra_100]⟩
    · exact ⟨i, 2, by simp [exi_103, max_101, tra_100]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := transform_quadruple_comp k k' (pro_100 ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := transform_quadruple_eq_perm (F := F) k
    obtain ⟨σ, e, he⟩ := projective_transform_eq_twisted_perm a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact transform_eighth_power_eq_1 k _ (projective_transform_eighth_power_eq a ζ i hz ha)

theorem minor_relations_closed {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ exists_finite_bihomogeneous_relations D δ a ζ ∧ (∀ j, a j ∈ exists_finite_bihomogeneous_relations D δ a ζ) ∧ (∀ p q, exi_101 D a p q ∈ exists_finite_bihomogeneous_relations D δ a ζ) ∧
    ∀ b, AnalyticLocalSection a ζ b → loc_100 b ∈ exists_finite_bihomogeneous_relations D δ a ζ ∧ valuation_center_1 D δ b ∈ exists_finite_bihomogeneous_relations D δ a ζ ∧
      gro_100 D δ b ∈ exists_finite_bihomogeneous_relations D δ a ζ ∧ dis_108 D δ b ∈ exists_finite_bihomogeneous_relations D δ a ζ ∧
      dis_108 D δ ![b 0, b 2, b 1, b 3] ∈ exists_finite_bihomogeneous_relations D δ a ζ ∧ ∀ m, m768693 D δ b m ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
  refine ⟨by simp [exists_finite_bihomogeneous_relations], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [exists_finite_bihomogeneous_relations, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem minor_value_le_square {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (exi_101 D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [exi_101, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have tangent_size_one_of_height_axioms : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have mat_106 : exi_101 D b i j = b i ^ 2 * D q := by
      simp only [exi_101, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [mat_106, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q tangent_size_one_of_height_axioms)
      _ = u (b i) ^ 2 := mul_one _

theorem valuation_minor_le_sq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (exi_101 D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (minor_value_le_square D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : exi_101 D b i j = -exi_101 D b j i := by simp only [exi_101]; ring
    rw [hs, Valuation.map_neg]
    exact (minor_value_le_square D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem derivation_det_expansion_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    row_100 D b c k = c (k.succAbove 2) * exi_101 D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * exi_101 D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * exi_101 D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [row_100, Matrix.det_fin_three, exi_101, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem integral_derivation_pair_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (exi_101 D b i j) ≤ μ ^ 2) ∧ (∀ k, u (row_100 D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (loc_100 b) ≤ μ ^ 8 := by
  have mat_106 := valuation_minor_le_sq D u b μ reg hb
  refine ⟨mat_106, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * exi_101 D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (exi_101 D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (mat_106 p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [derivation_det_expansion_1]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [loc_100]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem valuation_le_one_of_mul_eq {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem valuation_mul_le_mul_1 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem valuation_pow_le_pow {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem valuation_det_of_cubic_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (row_100 D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (m768693 D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold m768693
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem unit_two_derivation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (eva_108 : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (gro_100 D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (dis_108 D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (valuation_center_1 D δ b) ≤ 1) := by
  obtain ⟨mat_106, stable_subspace_of_commuting_span, hbe⟩ := integral_derivation_pair_bounds D u δ b μ reg del hb
  have hmi := valuation_det_of_cubic_bound D u δ b μ h2 stable_subspace_of_commuting_span
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun szp_100 => ?_⟩
  · refine valuation_le_one_of_mul_eq u (c := b 0 ^ 6) (pow_ne_zero _ (eva_108 0)) (n := m768693 D δ b 0 ^ 2 +
      b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) ?_ ?_
    · have := eva_108 0
      unfold gro_100
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := valuation_pow_le_pow u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := valuation_mul_le_mul_1 u (valuation_mul_le_mul_1 u (valuation_mul_le_mul_1 u (hb1 1) (hb1 2))
          (mat_106 1 3)) (mat_106 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine valuation_le_one_of_mul_eq u (c := b 2 ^ 13) (pow_ne_zero _ (eva_108 2)) (n := b 0 ^ 7 *
      m768693 D δ b 2 ^ 2 + exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3))
      ?_ ?_
    · have := eva_108 2
      unfold dis_108
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have abv_100 := valuation_pow_le_pow u (hmi 2) 2
        rw [← pow_mul] at abv_100
        have := valuation_mul_le_mul_1 u (valuation_pow_le_pow u (hb 0) 7) abv_100
        rwa [← pow_add] at this
      · have hA := valuation_mul_le_mul_1 u (valuation_mul_le_mul_1 u (valuation_pow_le_pow u (hb 2) 8) (hb1 3))
          (mat_106 0 1)
        have hB := valuation_mul_le_mul_1 u (valuation_mul_le_mul_1 u hbe (hb1 0)) (mat_106 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := valuation_mul_le_mul_1 u (mat_106 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : loc_100 b = 0
    · unfold valuation_center_1
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have h_le_6587 : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← szp_100 1]
      exact (Valuation.ne_zero_iff u).mpr (eva_108 1)
    have homogeneous_pred : u (lam D b) ≤ 1 := by
      refine valuation_le_one_of_mul_eq u (c := b 1 * b 3) (mul_ne_zero (eva_108 1) (eva_108 3)) (n := exi_101 D b 3 1)
        ?_ ?_
      · have := eva_108 1
        have := eva_108 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, szp_100 1, szp_100 3, ← pow_two]
        exact mat_106 3 1
    have hg : u (loc_100 b / b 3 ^ 8) ≤ 1 := by
      refine valuation_le_one_of_mul_eq u (c := b 3 ^ 8) (pow_ne_zero _ (eva_108 3)) (n := loc_100 b) ?_ ?_
      · have := eva_108 3
        field_simp
      · rw [Valuation.map_pow, szp_100 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, szp_100 1, szp_100 3, div_self hμ]
    have hN : u (δ (loc_100 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (loc_100 b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine valuation_le_one_of_mul_eq u (c := 2 * b 1 ^ 5) (mul_ne_zero h_le_6587 (pow_ne_zero _ (eva_108 1)))
      (n := lam D b * (δ (loc_100 b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (loc_100 b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := eva_108 1
      have := eva_108 3
      unfold valuation_center_1 symbol
      generalize δ (loc_100 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (loc_100 b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, szp_100 1, szp_100 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' homogeneous_pred hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem mk_pow_1 (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, one_eq_mk_zero]; simp
  | succ k ih =>
    rw [pow_succ, ih, compatible_correspondences_mul]
    push_cast
    congr 1 <;> ring

theorem eq_one_of_pow_eight_eq_one {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := mem_adjoin_root_of_map hx
  rw [mk_pow_1, one_eq_mk_zero] at h
  have h1 := congrArg eta_100 h
  have h2 := congrArg sum_109 h
  simp only [lex_real_part_of_pair, mem_level_of_galois_compatibility] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, one_eq_mk_zero]

theorem value_eq_one_of_eighth_pow_neg_one {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply eq_one_of_pow_eight_eq_one
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem value_root_twist_perm {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem max_value_eq_of_perm_values {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (wed_100 : ∀ j, v (b j) = v (a (σ j))) : n746359 v b = n746359 v a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [wed_100]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [wed_100] using this

theorem monomial_set_mul_closed {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ exists_finite_bihomogeneous_relations D δ a ζ)
    (hy : y ∈ exists_finite_bihomogeneous_relations D δ a ζ) : x / y ∈ valuation_monomial_lt_comparison D δ a ζ ∧ x * y ∈ valuation_monomial_lt_comparison D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := bounded_family_mul_inv (exists_finite_bihomogeneous_relations D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem value_div_le_one_iff {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem residue_derivative_local_section {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ResidueDerivationData D w u δ a z) (b : Fin 4 → F) (hb : AnalyticLocalSection a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ n746359 w b = n746359 w a ∧
    n746359 u b = n746359 u a ∧ n746359 u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = n746359 u a) ∧ u 2 = 1 ∧ sum_109 (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with h_arg_9354
  have h_loc_18056 : ζ ^ 8 = -1 := by rw [h_arg_9354, ← map_pow, h.exists_complementary_rational_matrices, map_neg, map_one]
  obtain ⟨-, -, -, h_le_562, h_ne_88⟩ := analytic_section_transform_rules a ζ
  obtain ⟨σ, e, he⟩ := h_le_562 b hb
  have prime_measure_eq_1 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h_loc_18056
    norm_num at h_loc_18056
  have hw := value_root_twist_perm w (value_eq_one_of_eighth_pow_neg_one w h_loc_18056) he
  have hu := value_root_twist_perm u (value_eq_one_of_eighth_pow_neg_one u h_loc_18056) he
  obtain ⟨h2g, h_le_4758, -, -⟩ := minor_relations_closed D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have bounded_field_representation_one : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have eva_108 : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [eq_lex_coordinates_of_ne_zero eva_108, h.place.1, h.place.2 c, neg_zero, one_eq_mk_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ prime_measure_eq_1) (h.exists_local_modular_solution.ne _)
  · exact h_ne_88 h_loc_18056 h.exists_local_modular_solution.eq b hb
  · exact max_value_eq_of_perm_values w σ hw
  · exact max_value_eq_of_perm_values u σ hu
  · intro h0
    have hle : u (a 0) ≤ n746359 u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.exists_local_modular_solution.ne 0 hle
  · intro j j' h_loc_15441
    rw [hw, hw] at h_loc_15441
    rw [hu, hu]
    have eva_108 := h.exists_local_modular_solution.ne (σ j')
    have hmem := (monomial_set_mul_closed D δ a ζ (h_le_4758 (σ j)) (h_le_4758 (σ j'))).1
    have hs := (h.coordinate_sum_and_unit_bound _ hmem).2 ((value_div_le_one_iff w eva_108).mpr h_loc_15441)
    exact (value_div_le_one_iff u eva_108).mp hs
  · intro j j' h_loc_15441
    rw [hu, hu]
    exact h.algebraic_parameter_condition u h.place (σ j) (σ j') (σ.injective.ne h_loc_15441)
  · have := bounded_field_representation_one 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ valuation_monomial_lt_comparison D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (monomial_set_mul_closed D δ a ζ h2g h2g).2
    rw [(h.coordinate_sum_and_unit_bound 4 hmem).1]
    have := bounded_field_representation_one 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, one_eq_mk_zero, mem_level_of_galois_compatibility, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem valuation_map_root_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h_loc_9582 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem derivation_const_pow_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem list_power_mem {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ bounded_multi_indices N L) : ∀ k : ℕ, g ^ k ∈ bounded_multi_indices (k * N) L
  | 0 => by simpa using (bounded_family_mul_inv L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (bounded_family_mul_inv L).2.2.1 _ _ _ _ (list_power_mem L N g hg k) hg

theorem residue_comparison_mul_unit {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : Place_1 K u)
    (hs : ∀ g ∈ T, sum_109 (w g) = sum_109 (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : local_coordinate_transfer_condition w u (g * c) := by
  simp only [local_coordinate_transfer_condition, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [sum_109]
  · rw [(hs g hg).1]
    exact (mem_valuation_subring_iff h0 (hP.1 g)).mp h1

theorem local_section_derivation_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ResidueDerivationData D w u δ a z) (b : Fin 4 → F) (hb : AnalyticLocalSection a (algebraMap K F z) b) :
    (∀ j j', local_coordinate_transfer_condition w u (b j / b j')) ∧ (∀ p q j, local_coordinate_transfer_condition w u (exi_101 D b p q / b j ^ 2)) ∧
    (∀ j, local_coordinate_transfer_condition w u (loc_100 b / b j ^ 8)) ∧ (∀ m j, local_coordinate_transfer_condition w u (m768693 D δ b m / b j ^ 3)) ∧
    (∀ j, local_coordinate_transfer_condition w u (gro_100 D δ b * b j)) ∧ (∀ j, local_coordinate_transfer_condition w u (dis_108 D δ b * b j)) ∧
    (∀ j, local_coordinate_transfer_condition w u (dis_108 D δ ![b 0, b 2, b 1, b 3] * b j)) ∧ local_coordinate_transfer_condition w u (valuation_center_1 D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (analytic_section_transform_rules a ζ).2.2.2.1 b hb
  have hC := minor_relations_closed D δ a ζ
  have hA := bounded_family_mul_inv (exists_finite_bihomogeneous_relations D δ a ζ)
  have g1 : ∀ x, x ∈ exists_finite_bihomogeneous_relations D δ a ζ → x ∈ bounded_multi_indices 1 (exists_finite_bihomogeneous_relations D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ bounded_multi_indices N (exists_finite_bihomogeneous_relations D δ a ζ) → g ∈ valuation_monomial_lt_comparison D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ valuation_monomial_lt_comparison D δ a ζ → w c = 1 → u c = 1 → local_coordinate_transfer_condition w u (g * c) :=
    fun g c hg hw hu => residue_comparison_mul_unit w u _ h.place h.coordinate_sum_and_unit_bound hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => valuation_map_root_neg_one v h.exists_complementary_rational_matrices
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => derivation_const_pow_mul D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have exists_uniform_valuation_bound_of_is_algebraic := list_power_mem (exists_finite_bihomogeneous_relations D δ a ζ)
  have ga : ∀ j, a j ∈ bounded_multi_indices 1 (exists_finite_bihomogeneous_relations D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : exi_101 D b p q / b j ^ 2 =
        (exi_101 D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [exi_101, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (exists_uniform_valuation_bound_of_is_algebraic 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : loc_100 b / b j ^ 8 = (loc_100 b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (exists_uniform_valuation_bound_of_is_algebraic 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : m768693 D δ b m / b j ^ 3 = (m768693 D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (exists_uniform_valuation_bound_of_is_algebraic 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : gro_100 D δ b * b j = (gro_100 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : dis_108 D δ b * b j = (dis_108 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : dis_108 D δ ![b 0, b 2, b 1, b 3] * b j =
        (dis_108 D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (valuation_center_1 D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem local_section_residue_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ResidueDerivationData D w u δ a z) (b : Fin 4 → F) (hb : AnalyticLocalSection a (algebraMap K F z) b) :
    ∃ com_109, w (b com_109) = n746359 w b ∧ u (b com_109) = n746359 u a ∧ ∀ j, u (b j) ≤ n746359 u a := by
  obtain ⟨_, _, _, hu, _, h_loc_11950, _⟩ := residue_derivative_local_section D w u δ a z h b hb
  obtain ⟨com_109, -, matrix_comparison_of_local_data⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ n746359 u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨com_109, matrix_comparison_of_local_data.symm, le_antisymm (hle com_109) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b com_109)
  refine Finset.sup_le fun j _ => h_loc_11950 j com_109 ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) matrix_comparison_of_local_data

theorem normalized_ratio_local_bound {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (com_109 : Fin 4) (n : ℕ) (g : F) (hw : w (b com_109) = n746359 w b) (hu : u (b com_109) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : local_coordinate_transfer_condition w u (g / b com_109 ^ n)) : 0 ≤ sum_109 (w g / n746359 w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem local_section_valuation_estimate_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ResidueDerivationData D w u δ a z) (b : Fin 4 → F) (hb : AnalyticLocalSection a (algebraMap K F z) b) :
    0 ≤ sum_109 (f670928 D w b) ∧ sum_109 (e721402 w b) = 0 ∧ e721402 w b ≠ 0 ∧ 0 ≤ sum_109 (o153732 D w b) ∧
    0 ≤ sum_109 (o097893 w b) ∧ 0 ≤ sum_109 (exists_factorial_unit_bound D w b) := by
  obtain ⟨eva_108, _, _, _, hμ, h_loc_11950, hmax, _⟩ := residue_derivative_local_section D w u δ a z h b hb
  obtain ⟨log_height_rat_cast_le_1, mat_106, hbe, _⟩ := local_section_derivation_estimate D w u δ a z h b hb
  obtain ⟨com_109, hw, hu, hle⟩ := local_section_residue_bound D w u δ a z h b hb
  obtain ⟨analytic_norm_bound_eq, -, hlo_152⟩ := integral_derivation_pair_bounds D u δ b (n746359 u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ sum_109 (w (exi_101 D b p q) / n746359 w b ^ 2) := fun p q =>
    normalized_ratio_local_bound w u b _ com_109 2 _ hw hu hμ (analytic_norm_bound_eq p q) (mat_106 p q com_109)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = n746359 u a := by
    rcases le_total (w (b 0)) (w (b 1)) with hei_103 | hlo_156
    · refine ⟨1, (max_eq_right hei_103).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (h_loc_11950 0 1 hei_103)] at this
    · refine ⟨0, (max_eq_left hlo_156).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (h_loc_11950 1 0 hlo_156)] at this
  obtain ⟨j, hj, h_loc_14599⟩ := hem
  have h_loc_1455 : e721402 w b = w (b j / b com_109) := by
    show max (w (b 0)) (w (b 1)) / n746359 w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, normalized_ratio_local_bound w u b _ com_109 8 _ hw hu hμ hlo_152 (hbe com_109), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
    show 0 ≤ sum_109 ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) / n746359 w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [h_loc_1455, (log_height_rat_cast_le_1 j com_109).1, Valuation.map_div, h_loc_14599, hu, div_self hμ, one_eq_mk_zero, mem_level_of_galois_compatibility, neg_zero]
  · rw [h_loc_1455]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (eva_108 j) (eva_108 com_109))
  · show 0 ≤ sum_109 (max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) / n746359 w b ^ 2)
    rcases max_choice (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem exists_max_value_index {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = n746359 w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem maximizer_transfer {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (eventually_eq_of_equal_invariants : Fin 4)
    (hj0 : w (b eventually_eq_of_equal_invariants) = n746359 w b) : u (b eventually_eq_of_equal_invariants) = n746359 u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ eventually_eq_of_equal_invariants)
  · refine Finset.sup_le fun j _ => hmono j eventually_eq_of_equal_invariants ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem second_entry_eq_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h_ne_88 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ n746359 w b)
    (h2 : w (b 2) ≠ n746359 w b) : w (b 1) = n746359 w b := by
  have hle : ∀ j, w (b j) ≤ n746359 w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := exists_max_value_index w b
  have h3 : w (b 3) = n746359 w b := by
    fin_cases eventually_eq_of_equal_invariants
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have analytic_at_of_local_condition : w (b 0) < n746359 w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < n746359 w b := lt_of_le_of_ne (hle 1) h1
  have exists_square_decomposition_of_quartic : w (b 2) < n746359 w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = n746359 w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ analytic_at_of_local_condition zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < n746359 w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ exists_square_decomposition_of_quartic zero_le (by norm_num)
  rw [h_ne_88] at e1
  exact absurd e1 (ne_of_lt e2)

theorem local_section_derivation_estimate_1 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ResidueDerivationData D w u δ a z) (b : Fin 4 → F) (hb : AnalyticLocalSection a (algebraMap K F z) b) :
    (∀ k, 0 ≤ sum_109 (exi_136 D w δ b k)) ∧ 0 ≤ sum_109 (val_173 D w δ b) := by
  obtain ⟨eva_108, h_ne_88, -, h_loc_6260, h_le_8425, hmono, -, hu2, -, -⟩ := residue_derivative_local_section D w u δ a z h b hb
  obtain ⟨-, -, -, h_arg_4684, h_mem_251, h_le_2615, h_arg_7692, -⟩ := local_section_derivation_estimate D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ n746359 u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := unit_two_derivation_bounds D u δ b (n746359 u b) h.reg h.del hu2 hbu eva_108
  constructor
  · intro k
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := exists_max_value_index w b
    have h_loc_22517 := maximizer_transfer w u b hmono eventually_eq_of_equal_invariants hj0
    have hD := (integral_derivation_pair_bounds D u δ b (n746359 u b) h.reg h.del hbu).2.1 k
    have h_lt_332 : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (m768693 D δ b k / b eventually_eq_of_equal_invariants ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, h_loc_22517, m768693, map_mul, h_lt_332, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (h_arg_4684 k eventually_eq_of_equal_invariants).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold val_173
    split_ifs with hA hB
    · have hk := (h_mem_251 0).2 (hE.1 (maximizer_transfer w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (h_le_2615 2).2 (hE.2.1 (maximizer_transfer w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := second_entry_eq_max w b h_ne_88 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ n746359 u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [eva_108]
      have hle_121 := unit_two_derivation_bounds D u δ ![b 0, b 2, b 1, b 3] (n746359 u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = n746359 u b := maximizer_transfer w u b hmono 1 hw1
      have hle : u (dis_108 D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := hle_121.2.1 hu1
      have hk := (h_arg_7692 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem max_valuation_four_eq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem value_eq_of_eighth_power_cancellation {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with hlt | hlt
  · have h_loc_9582 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h_loc_9582 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem local_section_valuation_comparison {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ResidueDerivationData D w u δ a z) (b : Fin 4 → F) (hb : AnalyticLocalSection a (algebraMap K F z) b) :
    measure_regular_on D w δ b → o097893 w b < e721402 w b ^ 8 → 0 ≤ sum_109 (w (valuation_center_1 D δ b)) := by
  intro hR hnb
  obtain ⟨eva_108, h_ne_88, -, -, -, hmono, hmax, hu2, -, -⟩ := residue_derivative_local_section D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have hN : n746359 w b ≠ 0 := by
    have hle : w (b 0) ≤ n746359 w b := by
      rw [max_valuation_four_eq]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have lie_103 : 0 < n746359 w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (loc_100 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold o097893 e721402 at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right lie_103).mp hnb
  have hei_103 : w (b 0) = w (b 1) := value_eq_of_eighth_power_cancellation w _ _ hbe
  have h_loc_3232 : max (w (b 2)) (w (b 3)) = n746359 w b := by
    unfold measure_regular_on at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), max_valuation_four_eq] at hem
      rw [max_valuation_four_eq]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have h_loc_13543 : n746359 w (exi_116 b) = n746359 w b := by
        rw [max_valuation_four_eq, max_valuation_four_eq]
        simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold e721402 at hA
      rw [h_loc_13543, div_eq_one_iff_eq hN] at hA
      simpa only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply value_eq_of_eighth_power_cancellation w
    have h_loc_18397 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination h_ne_88
    rw [← h_loc_18397, h_loc_3232]
    have hM : max (w (b 0)) (w (b 1)) ≤ n746359 w b := by rw [max_valuation_four_eq]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have h_loc_3347 : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 hei_103.le) (hmono 1 0 hei_103.ge)
  have h_le_2624 : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have h_loc_17818 := hmax 0 1 (by decide)
  have h_mem_1088 := hmax 2 3 (by decide)
  rw [← h_loc_3347, max_self] at h_loc_17818
  rw [← h_le_2624, max_self] at h_mem_1088
  have szp_100 : ∀ j, u (b j) = n746359 u a := by
    intro j
    fin_cases j
    exacts [h_loc_17818, h_loc_3347 ▸ h_loc_17818, h_mem_1088, h_le_2624 ▸ h_mem_1088]
  have hE := (unit_two_derivation_bounds D u δ b (n746359 u a) h.reg h.del hu2 (fun j => (szp_100 j).le) eva_108).2.2 szp_100
  exact (local_section_derivation_estimate D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem secondary_value_zero : sum_109 (0 : Γ) = 0 := by simp [sum_109]

theorem sum_compl_coordinates_vanishes_at_one : sum_109 (1 : Γ) = 0 := by rw [one_eq_mk_zero, mem_level_of_galois_compatibility, neg_zero]

theorem neg_lex_second_mul_of_ne_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y :=
  (mul_coordinates hx hy).2

theorem order_inv_2 (x : Γ) : sum_109 x⁻¹ = -sum_109 x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, secondary_value_zero, neg_zero]
  have h1 := neg_lex_second_mul_of_ne_zero hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, sum_compl_coordinates_vanishes_at_one] at h1
  omega

theorem order_pow_eq_mul (x : Γ) (n : ℕ) : sum_109 (x ^ n) = n * sum_109 x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, sum_compl_coordinates_vanishes_at_one, secondary_value_zero, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), secondary_value_zero, mul_zero]
  induction n with
  | zero => rw [pow_zero, sum_compl_coordinates_vanishes_at_one]; simp
  | succ n ih =>
    rw [pow_succ, neg_lex_second_mul_of_ne_zero (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem order_mul_nonneg {x y : Γ} (hx : 0 ≤ sum_109 x) (hy : 0 ≤ sum_109 y) : 0 ≤ sum_109 (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, secondary_value_zero]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, secondary_value_zero]
  rw [neg_lex_second_mul_of_ne_zero h0 h1]
  omega

theorem order_pow_nonneg {x : Γ} (hx : 0 ≤ sum_109 x) (n : ℕ) : 0 ≤ sum_109 (x ^ n) := by
  rw [order_pow_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem order_max_nonneg_1 {x y : Γ} (hx : 0 ≤ sum_109 x) (hy : 0 ≤ sum_109 y) : 0 ≤ sum_109 (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem order_sup_nonneg_2 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ sum_109 (f i)) :
    0 ≤ sum_109 (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ sum_109 x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ sum_109 ⊥
    rw [hb, secondary_value_zero]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem order_fourth_power_ratio_nonneg {e n m f : Γ} (he : 0 ≤ sum_109 e) (hn : 0 ≤ sum_109 n) (hm : sum_109 m = 0)
    (hm0 : m ≠ 0) (hf : sum_109 f = 0) (eq_zero_of_rat_mul_integral : f ≠ 0) :
    0 ≤ sum_109 (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, secondary_value_zero]
  by_cases form_nonneg_of_mem : n = 0
  · rw [form_nonneg_of_mem, zero_pow (by norm_num), mul_zero, zero_div, secondary_value_zero]
  have hc : sum_109 (f * m ^ 8) = 0 := by
    rw [neg_lex_second_mul_of_ne_zero eq_zero_of_rat_mul_integral (pow_ne_zero _ hm0), order_pow_eq_mul, hf, hm]
    simp
  have first_period_eq : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr form_nonneg_of_mem) (le_max_left _ _))
  have hM : sum_109 (max n (f * m ^ 8)) = sum_109 n ∨ sum_109 (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, neg_lex_second_mul_of_ne_zero (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ form_nonneg_of_mem))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) first_period_eq)), order_inv_2,
    neg_lex_second_mul_of_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ form_nonneg_of_mem),
    neg_lex_second_mul_of_ne_zero (pow_ne_zero _ hm0) first_period_eq, order_pow_eq_mul, order_pow_eq_mul,
    order_pow_eq_mul, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem order_bound_of_local_sections {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : sum_109 (w 4) = 0) (h_loc_2751 : w 4 ≠ 0)
    (hc : ∀ b, AnalyticLocalSection a ζ b → 0 ≤ sum_109 (f670928 D w b) ∧ sum_109 (e721402 w b) = 0 ∧ e721402 w b ≠ 0 ∧
      0 ≤ sum_109 (o153732 D w b) ∧ 0 ≤ sum_109 (o097893 w b) ∧ 0 ≤ sum_109 (exists_factorial_unit_bound D w b) ∧ (∀ k, 0 ≤ sum_109 (exi_136 D w δ b k)) ∧
      0 ≤ sum_109 (val_173 D w δ b) ∧ (measure_regular_on D w δ b → o097893 w b < e721402 w b ^ 8 → 0 ≤ sum_109 (w (valuation_center_1 D δ b)))) :
    0 ≤ sum_109 (valuation_parameter_1 D w δ a ζ) ∧ 0 ≤ sum_109 (zpow_mul_mem_padic_int_iff D w δ a ζ) := by
  have hB := analytic_section_transform_rules a ζ
  have hz2 : ∀ b, AnalyticLocalSection a ζ b → measure_regular_on D w δ b → 0 ≤ sum_109 (distinguished_value_1 D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, h_ne_zero_364, hnn, hnb, -, -, -, h_loc_9086⟩ := hc b hb
    unfold distinguished_value_1
    refine order_max_nonneg_1 (order_max_nonneg_1 (order_pow_nonneg (order_mul_nonneg hnn hep) 2) ?_) ?_
    · unfold p531163
      exact order_fourth_power_ratio_nonneg hep hnb hem h_ne_zero_364 h4 h_loc_2751
    · split_ifs with hlt
      · exact order_pow_nonneg (h_loc_9086 hR hlt) 2
      · rw [secondary_value_zero]
  have hle_114 : ∀ b, AnalyticLocalSection a ζ b → 0 ≤ sum_109 (dis_105 D w δ b) := by
    intro b hb
    unfold dis_105
    exact order_sup_nonneg_2 _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨h_loc_4543, -, -, -, -, -, h_arg_3216, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold valuation_parameter_1
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact order_pow_nonneg (order_max_nonneg_1 (order_mul_nonneg hpn h_loc_4543)
        (order_pow_nonneg (hmn 2) 2)) 2
    · exact order_pow_nonneg (order_max_nonneg_1 h_loc_4543 (order_sup_nonneg_2 _ _ h_arg_3216)) 4
  · unfold zpow_mul_mem_padic_int_iff
    split_ifs with h1 h2
    · unfold valuation_threshold
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact order_mul_nonneg hnn hep
      · exact hle_114 _ (hB.2.1 _)
    · exact hle_114 _ (hB.2.1 _)
    · exact hle_114 _ hB.1

end polynomial_valuation_condition_holds_8

theorem polynomial_valuation_condition_holds_8 : pol_112 := by
  intro K F _ _ _ _ _ D S a z X hz hme_100 h_loc_19713 d n hn h_loc_5964
  obtain ⟨u, hlg, hcst, hD, h_loc_11417, h_le_1261⟩ := h_loc_5964
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases h_loc_2606 : D g = 0
    · rw [h_loc_2606, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => h_loc_2606 (by rw [h0, map_zero])
    have h_loc_1141 : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have h_loc_23061 : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr h_loc_2606
    rw [polynomial_valuation_condition_holds_8.mem_valuation_subring_iff h_loc_1141 (hlg g)] at hg
    rw [polynomial_valuation_condition_holds_8.mem_valuation_subring_iff h_loc_23061 (hlg _)]
    exact le_trans hn ((hD g h_loc_2606).1 hg)
  have hS : polynomial_valuation_condition_holds_8.ResidueDerivationData D (S.w d) u (S.δ d) a z :=
    ⟨hz, hme_100, h_loc_19713, ⟨hlg, hcst⟩, reg, h_loc_11417, h_le_1261⟩
  have hB := polynomial_valuation_condition_holds_8.analytic_section_transform_rules a (algebraMap K F z)
  have hc : ∀ b, polynomial_valuation_condition_holds_8.AnalyticLocalSection a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := polynomial_valuation_condition_holds_8.local_section_valuation_estimate_2 D (S.w d) u (S.δ d) a z hS b hb
    let h2 := polynomial_valuation_condition_holds_8.local_section_derivation_estimate_1 D (S.w d) u (S.δ d) a z hS b hb
    let h3 := polynomial_valuation_condition_holds_8.local_section_valuation_comparison D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := polynomial_valuation_condition_holds_8.residue_derivative_local_section D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := polynomial_valuation_condition_holds_8.order_bound_of_local_sections D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (polynomial_valuation_condition_holds_8.local_section_valuation_estimate_2 D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := polynomial_valuation_condition_holds_8.local_section_valuation_estimate_2 D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end w_arith.ExtValProp
