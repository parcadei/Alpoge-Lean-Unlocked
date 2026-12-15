import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace exists_common_maximizer

variable {F : Type} [Field F]

def MonomialPhaseOperator (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma phase_monomial_ne_zero {L : List F} {B : ℕ} {g : F} (hg : g ∈ MonomialPhaseOperator L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma monomial_phase_operator_mono {L : List F} {B B' : ℕ} (h : B ≤ B') : MonomialPhaseOperator L B ⊆ MonomialPhaseOperator L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma phase_monomials_subset_bounded_monomials {L : List F} {B : ℕ} (h : B ≤ 400) : MonomialPhaseOperator L B ⊆ bounded_multi_indices 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma zero_mem_monomial_phase_operator (L : List F) : (1 : F) ∈ MonomialPhaseOperator L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma mem_monomial_phase_operator_one {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ MonomialPhaseOperator L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma monomial_phase_mul_mem {L : List F} {vector_submodule_of_matrix differential_field_condition_11 : ℕ} {g h : F} (hg : g ∈ MonomialPhaseOperator L vector_submodule_of_matrix) (hh : h ∈ MonomialPhaseOperator L differential_field_condition_11) :
    g * h ∈ MonomialPhaseOperator L (vector_submodule_of_matrix + differential_field_condition_11) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma monomial_phase_inv_mem {L : List F} {B : ℕ} {g : F} (hg : g ∈ MonomialPhaseOperator L B) : g⁻¹ ∈ MonomialPhaseOperator L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ MonomialPhaseOperator L B, x = w g ∧ x' = w' g

def valuation_orbit_relation : Prop := ∀ g ∈ bounded_multi_indices 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma divisor_space_mono {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, monomial_phase_operator_mono h hg, rfl, rfl⟩

lemma matrix_value_one : R L w w' 0 1 1 := Or.inr ⟨1, zero_mem_monomial_phase_operator L, by simp, by simp⟩

lemma valuation_relation_one_of_mem {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, mem_monomial_phase_operator_one hx h0, rfl, rfl⟩

lemma relation_mul {vector_submodule_of_matrix differential_field_condition_11 : ℕ} {x x' y y' : Γ} (hx : R L w w' vector_submodule_of_matrix x x') (hy : R L w w' differential_field_condition_11 y y') :
    R L w w' (vector_submodule_of_matrix + differential_field_condition_11) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, monomial_phase_mul_mem hg hh, by simp, by simp⟩

lemma rel_inv {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, monomial_phase_inv_mem hg, by simp, by simp⟩

lemma quotient_relation {vector_submodule_of_matrix differential_field_condition_11 : ℕ} {x x' y y' : Γ} (hx : R L w w' vector_submodule_of_matrix x x') (hy : R L w w' differential_field_condition_11 y y') :
    R L w w' (vector_submodule_of_matrix + differential_field_condition_11) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact relation_mul hx (rel_inv hy)

lemma valuation_relation_pow_1 {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (matrix_value_one : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact relation_mul ih hx

lemma eq_zero_iff_of_rel {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [phase_monomial_ne_zero hg]

lemma le_iff_of_bounded_relation (hA : valuation_orbit_relation L w w') {vector_submodule_of_matrix differential_field_condition_11 : ℕ} (hB : vector_submodule_of_matrix + differential_field_condition_11 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' vector_submodule_of_matrix x x') (hy : R L w w' differential_field_condition_11 y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [phase_monomial_ne_zero hg]
  have h0 := phase_monomial_ne_zero hh
  have key := hA (g * h⁻¹) (phase_monomials_subset_bounded_monomials hB (monomial_phase_mul_mem hg (monomial_phase_inv_mem hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma lt_iff_of_related (hA : valuation_orbit_relation L w w') {vector_submodule_of_matrix differential_field_condition_11 : ℕ} (hB : vector_submodule_of_matrix + differential_field_condition_11 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' vector_submodule_of_matrix x x') (hy : R L w w' differential_field_condition_11 y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, le_iff_of_bounded_relation hA (by omega) hy hx]

lemma r_eq_of_denominator_ne_zero (hA : valuation_orbit_relation L w w') {vector_submodule_of_matrix differential_field_condition_11 : ℕ} (hB : vector_submodule_of_matrix + differential_field_condition_11 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' vector_submodule_of_matrix x x') (hy : R L w w' differential_field_condition_11 y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, le_iff_of_bounded_relation hA hB hx hy, le_iff_of_bounded_relation hA (by omega) hy hx]

lemma relation_max_of_le_iff {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma relation_max_of_budget (hA : valuation_orbit_relation L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  relation_max_of_le_iff (le_iff_of_bounded_relation hA hB hx hy) hx hy

lemma rel_min (hA : valuation_orbit_relation L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((le_iff_of_bounded_relation hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((le_iff_of_bounded_relation hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma relation_finset_sup (hA : valuation_orbit_relation L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (le_iff_of_bounded_relation hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma relation_ite_congr {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma comparison_product_four {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact relation_mul (relation_mul (relation_mul (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma choose_eq_of_predicate_iff {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section h_arg_7247

variable {K : Type} [Field K] [Algebra K F]

def PairedRepresentationBounds (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ exists_integral_adjoint_separator D (v i / v j) ∈ L ∧ sec_103 D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma PairedRepresentationBounds.comp {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) (f : Fin 4 → Fin 4) : PairedRepresentationBounds D δ L (v ∘ f) :=
  fun i j k => wed_100 (f i) (f j) (f k)

lemma PairedRepresentationBounds.mul_eq_map_inv_of_inv_eq {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) (i : Fin 3) : PairedRepresentationBounds D δ L (mul_eq_map_inv_of_inv_eq i v) :=
  wed_100.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma pair_swap_eq_comp_swaps (v : Fin 4 → F) : exi_116 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma PairedRepresentationBounds.exi_116 {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) : PairedRepresentationBounds D δ L (exi_116 v) := by
  rw [pair_swap_eq_comp_swaps]; exact wed_100.comp _

variable (hA : valuation_orbit_relation L w w') {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v)
include hA wed_100

lemma tuple_max_relation : R L w w' 1 (n746359 w v) (n746359 w' v) := by
  unfold n746359; exact relation_finset_sup hA (by norm_num) _ _ fun i => valuation_relation_one_of_mem (wed_100 i i i).1

lemma pair_comparison (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact divisor_space_mono (by norm_num) (quotient_relation (relation_mul (relation_mul (valuation_relation_one_of_mem (wed_100 i j i).1) (valuation_relation_one_of_mem (wed_100 j i i).1))
    (valuation_relation_pow_1 7 (valuation_relation_one_of_mem (wed_100 i j i).2.2.1))) (valuation_relation_pow_1 2 (tuple_max_relation hA wed_100)))

lemma height_comparison_1 : R L w w' 11 (f670928 D w v) (f670928 D w' v) := by
  unfold f670928; exact relation_finset_sup hA (by norm_num) _ _ fun c => pair_comparison hA wed_100 c.1 c.2

lemma relation_pair_height : R L w w' 11 (o153732 D w v) (o153732 D w' v) := by
  unfold o153732; exact relation_max_of_budget hA (by norm_num) (pair_comparison hA wed_100 0 1) (pair_comparison hA wed_100 2 3)

lemma jacobian_comparison : R L w w' 15 (jacobian_matrix_identity D w δ v) (jacobian_matrix_identity D w' δ v) := by
  unfold jacobian_matrix_identity; simp only [map_mul, map_pow, map_prod]
  exact divisor_space_mono (by norm_num) (quotient_relation (relation_mul (comparison_product_four _ _ fun i => valuation_relation_one_of_mem (wed_100 i i i).1)
    (valuation_relation_pow_1 7 (valuation_relation_one_of_mem (wed_100 1 2 3).2.2.2))) (valuation_relation_pow_1 4 (tuple_max_relation hA wed_100)))

lemma rel_scaled_block_height : R L w w' 2 (scaled_from_cols_weight_le w v) (scaled_from_cols_weight_le w' v) := by
  unfold scaled_from_cols_weight_le
  exact divisor_space_mono (by norm_num) (quotient_relation (rel_min hA (by norm_num)
    (relation_max_of_budget hA (by norm_num) (valuation_relation_one_of_mem (wed_100 0 0 0).1) (valuation_relation_one_of_mem (wed_100 1 1 1).1))
    (relation_max_of_budget hA (by norm_num) (valuation_relation_one_of_mem (wed_100 2 2 2).1) (valuation_relation_one_of_mem (wed_100 3 3 3).1))) (tuple_max_relation hA wed_100))

lemma generator_bound_iff_product_le : SquareCornerBounds D w v ↔ SquareCornerBounds D w' v := by
  unfold SquareCornerBounds
  rw [lt_iff_of_related hA (by norm_num) (relation_pair_height hA wed_100) (height_comparison_1 hA wed_100),
    lt_iff_of_related hA (by norm_num) (valuation_relation_one_of_mem (wed_100 0 1 0).2.1) (valuation_relation_one_of_mem (wed_100 1 1 1).1),
    lt_iff_of_related hA (by norm_num) (valuation_relation_one_of_mem (wed_100 0 1 0).2.1) (valuation_relation_one_of_mem (wed_100 3 3 3).1)]

lemma rel_valuation_threshold (hj : distinguished_field_element_5 D δ v ∈ L) : R L w w' 15 (valuation_threshold_1 D w δ v) (valuation_threshold_1 D w' δ v) := by
  unfold valuation_threshold_1
  refine relation_ite_congr (generator_bound_iff_product_le hA wed_100) ?_ (relation_ite_congr (r_eq_of_denominator_ne_zero hA (by norm_num) (valuation_relation_one_of_mem (wed_100 0 0 0).1)
    (tuple_max_relation hA wed_100)) (jacobian_comparison hA wed_100) (jacobian_comparison hA wed_100.exi_116))
  simp only [map_mul, map_pow, map_prod]
  exact divisor_space_mono (by norm_num) (relation_mul (relation_mul (comparison_product_four _ _ fun i => valuation_relation_one_of_mem (wed_100 i i i).1)
    (valuation_relation_pow_1 7 (valuation_relation_one_of_mem hj))) (valuation_relation_pow_1 3 (tuple_max_relation hA wed_100)))

end h_arg_7247

lemma rel_four_terms {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 le_one_sub_inv_mul evr_100 blm_100 def_100 par_102 : Γ}
    (r1 : R L w w' B a1 evr_100) (r2 : R L w w' B a2 blm_100) (add_le_mul_add_div : R L w w' B a3 def_100)
    (mul_pow_add_sq_le : R L w w' B le_one_sub_inv_mul par_102) (h12 : a1 ≤ a2 ↔ evr_100 ≤ blm_100) (neg_three_quarters_lt_im : a3 ≤ le_one_sub_inv_mul ↔ def_100 ≤ par_102)
    (h13 : a1 ≤ a3 ↔ evr_100 ≤ def_100) (h_le_3817 : a1 ≤ le_one_sub_inv_mul ↔ evr_100 ≤ par_102) (h23 : a2 ≤ a3 ↔ blm_100 ≤ def_100)
    (h_loc_19667 : a2 ≤ le_one_sub_inv_mul ↔ blm_100 ≤ par_102) :
    R L w w' B (max (max a1 a2) (max a3 le_one_sub_inv_mul)) (max (max evr_100 blm_100) (max def_100 par_102)) := by
  refine relation_max_of_le_iff ?_ (relation_max_of_le_iff h12 r1 r2) (relation_max_of_le_iff neg_three_quarters_lt_im add_le_mul_add_div mul_pow_add_sq_le)
  have h_loc_20796 : (max a1 a2 = a2 ∧ max evr_100 blm_100 = blm_100) ∨ (max a1 a2 = a1 ∧ max evr_100 blm_100 = evr_100) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have h_loc_4531 : (max a3 le_one_sub_inv_mul = le_one_sub_inv_mul ∧ max def_100 par_102 = par_102) ∨ (max a3 le_one_sub_inv_mul = a3 ∧ max def_100 par_102 = def_100) := by
    by_cases c : a3 ≤ le_one_sub_inv_mul
    · exact Or.inl ⟨max_eq_right c, max_eq_right (neg_three_quarters_lt_im.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (neg_three_quarters_lt_im.mpr h))⟩
  rcases h_loc_20796 with ⟨h1, h_loc_21736⟩ | ⟨h1, h_loc_21736⟩ <;> rcases h_loc_4531 with ⟨h3, h_loc_24669⟩ | ⟨h3, h_loc_24669⟩ <;>
    rw [h1, h_loc_21736, h3, h_loc_24669] <;> assumption

lemma scaled_seventh_power_iff (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma sixth_mul_eighth_le_fourteenth_iff (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases blo_104 : J = 0
  · subst blo_104; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 blo_104)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [blo_104]

lemma seventh_le_fourteenth_iff (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma seventh_power_le_iff (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section finite_counting_condition_1

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : valuation_orbit_relation L w w')
include hA

lemma rel_strict_product_bounds {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) (hj : distinguished_field_element_5 D δ v ∈ L) :
    R L w w' 322 (strict_valuation_product_bounds D w δ v) (strict_valuation_product_bounds D w' δ v) := by
  have hE := height_comparison_1 hA wed_100
  have hN := relation_pair_height hA wed_100
  have hS := rel_scaled_block_height hA wed_100
  have blo_104 := rel_valuation_threshold hA wed_100 hj
  have hT := quotient_relation (valuation_relation_one_of_mem (w := w) (w' := w') (wed_100 0 1 0).2.1) (tuple_max_relation hA wed_100)
  have hB := quotient_relation (relation_mul (valuation_relation_pow_1 7 hT) (valuation_relation_pow_1 2 hE)) (valuation_relation_pow_1 5 hS)
  have hSE := relation_mul hS hE
  have hQ := quotient_relation (relation_mul (valuation_relation_pow_1 49 hT) (valuation_relation_pow_1 8 hE)) (valuation_relation_pow_1 41 hS)
  unfold strict_valuation_product_bounds
  refine rel_four_terms (divisor_space_mono (by norm_num) (valuation_relation_pow_1 7 (relation_mul hE hN))) (divisor_space_mono (by norm_num) (valuation_relation_pow_1 7 hB))
    (divisor_space_mono (by norm_num) (relation_mul (valuation_relation_pow_1 6 hSE) (valuation_relation_pow_1 8 blo_104))) (divisor_space_mono (by norm_num) (valuation_relation_pow_1 14 blo_104))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [seventh_power_le_iff, seventh_power_le_iff]; exact le_iff_of_bounded_relation hA (by norm_num) (relation_mul hE hN) hB
  · rw [sixth_mul_eighth_le_fourteenth_iff, sixth_mul_eighth_le_fourteenth_iff]; exact or_congr (eq_zero_iff_of_rel blo_104) (le_iff_of_bounded_relation hA (by norm_num) hSE blo_104)
  · exact le_iff_of_bounded_relation hA (by norm_num) (valuation_relation_pow_1 7 (relation_mul hE hN)) (relation_mul (valuation_relation_pow_1 6 hSE) (valuation_relation_pow_1 8 blo_104))
  · exact le_iff_of_bounded_relation hA (by norm_num) (valuation_relation_pow_1 7 (relation_mul hE hN)) (valuation_relation_pow_1 14 blo_104)
  · rw [scaled_seventh_power_iff, scaled_seventh_power_iff]; exact le_iff_of_bounded_relation hA (by norm_num) hQ (valuation_relation_pow_1 8 blo_104)
  · rw [seventh_le_fourteenth_iff, seventh_le_fourteenth_iff]; exact le_iff_of_bounded_relation hA (by norm_num) hB (valuation_relation_pow_1 2 blo_104)

lemma finite_valuation_condition_congr {u : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L u) : exists_transformed_value_lt_threshold D w u ↔ exists_transformed_value_lt_threshold D w' u := by
  unfold exists_transformed_value_lt_threshold
  exact exists_congr fun i => lt_iff_of_related hA (by norm_num) (relation_pair_height hA (wed_100.mul_eq_map_inv_of_inv_eq i)) (height_comparison_1 hA wed_100)

lemma rel_three_comparison_bound {u : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L u) (hj : ∀ i, distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ∈ L) :
    R L w w' 322 (arithmetic_compatibility_of_three_comparisons D w δ u) (arithmetic_compatibility_of_three_comparisons D w' δ u) := by
  unfold arithmetic_compatibility_of_three_comparisons
  by_cases h : exists_transformed_value_lt_threshold D w u
  · have h' := (finite_valuation_condition_congr hA wed_100).mp h
    rw [dif_pos h, dif_pos h',
      choose_eq_of_predicate_iff (fun i => lt_iff_of_related hA (by norm_num) (relation_pair_height hA (wed_100.mul_eq_map_inv_of_inv_eq i)) (height_comparison_1 hA wed_100)) h h']
    exact rel_strict_product_bounds hA (wed_100.mul_eq_map_inv_of_inv_eq _) (hj _)
  · have h' : ¬ exists_transformed_value_lt_threshold D w' u := fun h' => h ((finite_valuation_condition_congr hA wed_100).mpr h')
    rw [dif_neg h, dif_neg h']
    exact divisor_space_mono (by norm_num) (valuation_relation_pow_1 14 (relation_max_of_budget hA (by norm_num)
      (divisor_space_mono (by norm_num : 11 ≤ 15) (height_comparison_1 hA wed_100))
      (relation_finset_sup hA (by norm_num) _ _ fun k => jacobian_comparison hA (wed_100.comp (Equiv.swap 0 k)))))

lemma valuation_constraint_congr {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) (E : F) :
    valuation_constraint D w δ q v E ↔ valuation_constraint D w' δ q v E := by
  have h2 : ∀ i, (SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i v) ↔ SquareCornerBounds D w' (mul_eq_map_inv_of_inv_eq i v)) :=
    fun i => generator_bound_iff_product_le hA (wed_100.mul_eq_map_inv_of_inv_eq i)
  unfold valuation_constraint
  rw [generator_bound_iff_product_le hA wed_100, r_eq_of_denominator_ne_zero hA (by norm_num) (valuation_relation_one_of_mem (wed_100 0 0 0).1) (tuple_max_relation hA wed_100),
    lt_iff_of_related hA (by norm_num) (valuation_relation_one_of_mem (wed_100 0 0 0).1) (tuple_max_relation hA wed_100),
    r_eq_of_denominator_ne_zero hA (by norm_num) (valuation_relation_one_of_mem (wed_100 2 2 2).1) (tuple_max_relation hA wed_100),
    r_eq_of_denominator_ne_zero hA (by norm_num) (valuation_relation_one_of_mem (wed_100 3 3 3).1) (tuple_max_relation hA wed_100)]
  simp only [h2]

omit hA in
lemma rel_valuation {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) {E : F} (hE : valuation_constraint D w δ q v E)
    (hm : ∀ x ∈ valuation_parameters D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact divisor_space_mono (by norm_num) (quotient_relation (valuation_relation_one_of_mem (hm _ (by simp [valuation_parameters]))) (valuation_relation_one_of_mem (wed_100 0 0 0).1))
  · simp only [map_div₀]
    exact divisor_space_mono (by norm_num) (quotient_relation (valuation_relation_one_of_mem (hm _ (by simp [valuation_parameters]))) (valuation_relation_one_of_mem (wed_100 0 0 0).1))
  · exact divisor_space_mono (by norm_num) (valuation_relation_one_of_mem (hm _ (by simp [valuation_parameters])))

omit hA in
lemma rel_fixed_tripotent {v : Fin 4 → F} (wed_100 : PairedRepresentationBounds D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (exists_fixed_tripotent_of_idempotent w v E) (exists_fixed_tripotent_of_idempotent w' v E) := by
  unfold exists_fixed_tripotent_of_idempotent; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact divisor_space_mono (by norm_num) (valuation_relation_pow_1 7 (quotient_relation (relation_mul (valuation_relation_pow_1 2 (comparison_product_four _ _ fun i =>
    valuation_relation_one_of_mem (wed_100 i i i).1)) (valuation_relation_pow_1 7 hE)) (valuation_relation_one_of_mem (wed_100 0 0 0).1)))

end finite_counting_condition_1

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma valuation_factor_ne_zero (w : Valuation F Γ) {v : Fin 4 → F} (height_cons_one_le_sum : ∀ i, v i ≠ 0) : n746359 w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ n746359 w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (height_cons_one_le_sum 0) (le_zero_iff.mp this)

lemma derivative_pairing_ne_zero (w : Valuation F Γ) {v : Fin 4 → F} (height_cons_one_le_sum : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : f670928 D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : exists_integral_adjoint_separator D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (height_cons_one_le_sum i) (height_cons_one_le_sum j))
    refine div_ne_zero ?_ (pow_ne_zero _ (valuation_factor_ne_zero w height_cons_one_le_sum))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (height_cons_one_le_sum i) (height_cons_one_le_sum j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma three_comparison_bound_ne_zero (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u) : arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0 := by
  unfold arithmetic_compatibility_of_three_comparisons
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have height_cons_one_le_sum : ∀ i, mul_eq_map_inv_of_inv_eq h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (mul_eq_map_inv_of_inv_eq h.choose u i / mul_eq_map_inv_of_inv_eq h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.mat_109
      exact ⟨s i, s j, by simpa [mul_eq_map_inv_of_inv_eq, s] using hij⟩
    have hei_103 : mul_eq_map_inv_of_inv_eq h.choose u 0 + mul_eq_map_inv_of_inv_eq h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (mul_eq_map_inv_of_inv_eq h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (height_cons_one_le_sum i))
    have hS : scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq h.choose u) ≠ 0 := by
      unfold scaled_from_cols_weight_le
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (valuation_factor_ne_zero w height_cons_one_le_sum)
    have hX : ((w (mul_eq_map_inv_of_inv_eq h.choose u 0 + mul_eq_map_inv_of_inv_eq h.choose u 1) / n746359 w (mul_eq_map_inv_of_inv_eq h.choose u)) ^ 7 *
        f670928 D w (mul_eq_map_inv_of_inv_eq h.choose u) ^ 2 / scaled_from_cols_weight_le w (mul_eq_map_inv_of_inv_eq h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr hei_103) (valuation_factor_ne_zero w height_cons_one_le_sum))) (pow_ne_zero _ (derivative_pairing_ne_zero w height_cons_one_le_sum hm)))
        (pow_ne_zero _ hS))
    unfold strict_valuation_product_bounds
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (derivative_pairing_ne_zero w hu.ne hu.mat_109))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma paired_representation_bounds (u : Fin 4 → F) : PairedRepresentationBounds D δ (exists_finite_bihomogeneous_relations D δ u) u := by
  intro i j k
  unfold exists_finite_bihomogeneous_relations
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma distinguished_element_mem (u : Fin 4 → F) (i : Fin 3) : distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u) ∈ exists_finite_bihomogeneous_relations D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => distinguished_field_element_5 D δ (mul_eq_map_inv_of_inv_eq i u)) i)

lemma bounded_multi_indices_subset_append (L M : List F) : bounded_multi_indices 400 L ⊆ bounded_multi_indices 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section DifferentialExactness

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev differential_entries (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  exists_finite_bihomogeneous_relations D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => valuation_parameters D δ q (u ∘ σ)

lemma exists_common_coordinate_representative {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : valuation_orbit_relation (differential_entries D δ q u) w w') (k : Fin 4) :
    (integral_field_realization_norm_of_coords D w δ q u k = 0 ∧ integral_field_realization_norm_of_coords D w' δ q u k = 0) ∨
      ∃ g ∈ valuation_locus D δ q u, integral_field_realization_norm_of_coords D w δ q u k = w g ∧ integral_field_realization_norm_of_coords D w' δ q u k = w' g := by
  have wed_100 : PairedRepresentationBounds D δ (differential_entries D δ q u) u := fun i j k =>
    let h := paired_representation_bounds (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ valuation_parameters D δ q (u ∘ σ), x ∈ differential_entries D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ valuation_constraint D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ valuation_constraint D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (valuation_constraint_congr hA (wed_100.comp c.1) c.2)
  have hR : R (differential_entries D δ q u) w w' 161 (integral_field_realization_norm_of_coords D w δ q u k) (integral_field_realization_norm_of_coords D w' δ q u k) := by
    unfold integral_field_realization_norm_of_coords
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ valuation_constraint D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← choose_eq_of_predicate_iff hP h h']
      exact rel_fixed_tripotent (wed_100.comp _) (rel_valuation (wed_100.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, phase_monomials_subset_bounded_monomials (by norm_num) hg, h1, h2⟩

end DifferentialExactness

end exists_common_maximizer

open exists_common_maximizer in
theorem exists_common_maximizer : com_104 := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, bounded_multi_indices_subset_append _ _, fun hA k => exists_common_coordinate_representative hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (rel_three_comparison_bound (L := exists_finite_bihomogeneous_relations D δ u) hA (paired_representation_bounds u) (distinguished_element_mem u)).resolve_left
    fun h => three_comparison_bound_ne_zero w hu h.1
  exact ⟨g, phase_monomials_subset_bounded_monomials (by norm_num) hg, h1, h2⟩

end w_arith.LevelSeven_1
