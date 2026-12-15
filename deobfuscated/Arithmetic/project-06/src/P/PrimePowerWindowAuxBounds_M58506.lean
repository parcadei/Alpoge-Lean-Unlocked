module
public import P.LevelLeOfParameterSubset_M89751
public import P.ScaleErrorLeFourthPow_M21377

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights Real
open w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111 val_eq_hom_of_mem residue_congr_mul specialize_mv_polynomial)
open w_arith.polynomial_submodule_integrality_condition.lifted_basis_valuation_condition_1 (jacobian_eq_log_deriv_first finite_support_and_sum_log_height log_height_ratio_le_1)

namespace lifted_basis_valuation_condition_1

theorem auxiliary_index_card_le {a : ℕ} {G : ℕ → ℕ} (hG : SublatticeShiftAndTailConditions a G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ a) :
    g + m * (n * 1) ≤ G g := by
  have h₁ : g + m * (n * 1) ≤ (a + g + 2) * (a + g + 2) := by
    have h₀ := Nat.mul_le_mul hm hn
    have h₃ : (g + 1) * (a + 1) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [show (g + 1) * (a + 1) = g * a + g + a + 1 by ring] at h₃
    rw [mul_one]
    omega
  have h₂ : (a + g + 2) * (a + g + 2) ≤ (a + g + 2) ^ 4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  exact h₁.trans (h₂.trans (hG.scaled_span_pow_mul_mem g))

theorem quot_of_size_of_admissible_index {a : ℕ} {G : ℕ → ℕ} (hG : SublatticeShiftAndTailConditions a G) {g m k r : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K} (hT : admissible_pair_indices a P T) (hf : height_pair_condition_1 g P T m k f)
    (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) (i : Fin r) : Quo_100 (G g) P.x (f i) := by
  obtain ⟨p, q, hp, hq, tan_101, hpq⟩ := hf.2.2 i
  have height_bound_prod : Bounded_1 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := bounded_finset_prod Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => degree_coeff_bound_variable (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := mv_polynomial_mul_bounded_add hq (bounded_pow_1 height_bound_prod m)
  have hs : g + m * (P.n * 1) ≤ G g := auxiliary_index_card_le hG (by have := hf.2.1; omega) hT.2.1
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨p, q * (∏ l, X (T l)) ^ m, effective_form_bound_mono (hs.trans' (by omega)) hp, effective_form_bound_mono hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero tan_101 (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hpq, jacobian_eq_log_deriv_first hD, inv_pow, div_inv_eq_mul]
    ring

theorem prime_power_window_aux_bounds {a : ℕ} {G G' : ℕ → ℕ} (hS : SiegelGeneratorStep a G G') {g m k r M n : ℕ} (hr : m + k + r ≤ g)
    (hn : n ≤ a) (hM : M + 1 ≤ a) : r * G (G g) * (M + 1) + 2 * m * n ≤ G' g := by
  have hG := hS.1
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ a + G^[j] g := fun hx hij =>
    (hx.trans (hG.maj_100 hij le_rfl)).trans (Nat.le_add_left _ _)
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_of_growth i g
  have h1 : 2 ≤ G^[1] g := by have := hG.lev_100 g; simp only [Function.iterate_one]; omega
  have a1 : 4 * (r * G^[2] g + r + G^[2] g + 1) ≤ G^[3] g :=
    hG.add_mul_le_iterate (up ((by omega : r ≤ g).trans (hg 2)) le_rfl) (Nat.le_add_left _ _)
  have h_le_2793 : r * G^[2] g ≤ G^[3] g := by omega
  have a2 : 4 * (r * G^[2] g * (M + 1) + r * G^[2] g + (M + 1) + 1) ≤ G^[4] g :=
    hG.add_mul_le_iterate (up h_le_2793 le_rfl) (by omega)
  have a2' : r * G^[2] g * (M + 1) ≤ G^[4] g := by omega
  have evr_100 : 4 * (2 * m + 2 + m + 1) ≤ G^[2] g :=
    hG.add_mul_le_iterate (up h1 le_rfl) (up ((by omega : m ≤ g).trans (hg 1)) le_rfl)
  have h_loc_22413 : 2 * m ≤ G^[2] g := by omega
  have blm_100 : 4 * (2 * m * n + 2 * m + n + 1) ≤ G^[4] g := hG.add_mul_le_iterate (up h_loc_22413 (by norm_num)) (by omega)
  have h_loc_12487 : 2 * m * n ≤ G^[4] g := by omega
  have c1 : 4 * (r * G^[2] g * (M + 1) * (2 * m * n) + r * G^[2] g * (M + 1) + 2 * m * n + 1) ≤ G^[5] g :=
    hG.add_mul_le_iterate (up a2' le_rfl) (up h_loc_12487 le_rfl)
  have h_loc_7735 : r * G^[2] g * (M + 1) + 2 * m * n ≤ G^[5] g := by omega
  exact h_loc_7735.trans (hS.le (by norm_num) le_rfl)

end lifted_basis_valuation_condition_1

open lifted_basis_valuation_condition_1 in
theorem logarithmic_height_valuation_condition : LogarithmicHeights_1.lifted_basis_valuation_condition_1 := by
  intro hPL a G G' hS g P T m k r f hT hf hD
  have hG := hS.1
  have hP := hf.1
  have exists_strip_exp_power : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => hS.le hj le_rfl
  have hg' : g ≤ G' g := by simpa using exists_strip_exp_power 0 (by norm_num)
  have h_le_5658 : G (G g) ≤ G' g := exists_strip_exp_power 2 (by norm_num)
  have h_le_7478 : g ≤ G g := by simpa using hG.le_iterate_of_growth 1 g
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have hxE : ∀ b, Alg_102 (G g) (P.x ∘ T) (P.x b) := fun b => alg_111 h_le_7478 (hP.2.2.1 b)
  have hcard : Fintype.card (Fin (P.M + 1)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.2
    exact (by omega : P.M + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have log_height_rat_cast_le_1 : ∀ x, Quo_100 (G g) P.x x → Alg_102 (G (G g)) (P.x ∘ T) x :=
    fun x hx => law.quot (G g) (Fin (P.M + 1)) P.x x hcard hxE hx
  have halg : ∀ i, Alg_102 (G' g) (P.x ∘ T) (f i) :=
    fun i => alg_111 h_le_5658 (log_height_rat_cast_le_1 _ (quot_of_size_of_admissible_index hG hT hf hD i))
  refine ⟨halg, ?_⟩
  intro F _ _ z hz c
  have hc : ∀ w, c w = ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    fun w => rfl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hxz : ∀ b, P.x b ∈ z.A := fun b => hz _ (alg_111 hg' (hP.2.2.1 b))
  have h_loc_14555 : z.val 1 = 1 := by rw [val_eq_hom_of_mem z z.A.one_mem]; exact map_one z.φ
  have hy0 : z.val (P.x 0) = 1 := by rw [P.x_zero, h_loc_14555]
  have bounded_field_representation_one : Bounded_1 (G g) (1 : MvPolynomial (Fin (P.M + 1)) ℤ) := by
    have := bounded_int_const (σ := Fin (P.M + 1)) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow)
    simpa using this
  have hquot : ∀ i, Quo_100 (G g) (fun l => z.val (P.x l)) (z.val (f i)) := by
    intro i
    obtain ⟨p, q, hp, hq, tan_101, hpq⟩ := quot_of_size_of_admissible_index hG hT hf hD i
    obtain ⟨hlo_100, hqv⟩ := specialize_mv_polynomial z P.x hxz q
    obtain ⟨-, h_loc_17970⟩ := specialize_mv_polynomial z P.x hxz p
    have hinv : Quo_100 (G g) P.x (aeval P.x q)⁻¹ :=
      ⟨1, q, bounded_field_representation_one, hq, tan_101, by rw [map_one, mul_inv_cancel₀ tan_101]⟩
    have h_loc_24839 : (aeval P.x q)⁻¹ ∈ z.A := hz _ (alg_111 h_le_5658 (log_height_rat_cast_le_1 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have eva_108 : z.val (aeval P.x q) ≠ 0 := by
      intro h0
      have := residue_congr_mul z hlo_100 h_loc_24839
      rw [mul_inv_cancel₀ tan_101, h_loc_14555, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨p, q, hp, hq, by rwa [← hqv], ?_⟩
    rw [← hqv, ← h_loc_17970, ← residue_congr_mul z hlo_100 hfA, hpq]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_ratio_le_1 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_arg_3825
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with h_arg_14139
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hG.height (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
    simp only [show ∀ y : F, ht y = logHeight₁ y / finrank ℚ F from fun _ => rfl] at h
    rw [← h_arg_3825, ← h_arg_14139] at h
    have hsum : (∑ l, logHeight₁ (z.val (P.x l)) / d) * d ≤ (P.M + 1) * H := by
      rw [← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
      calc ∑ l, logHeight₁ (z.val (P.x l)) ≤ ∑ _l : Fin (P.M + 1), H := Finset.sum_le_sum fun l _ => hx1 l
        _ = (P.M + 1) * H := by simp
    have h2 := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_div_cancel₀ _ hd.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left hsum hA
    have hM : (1 : ℝ) ≤ P.M + 1 := by linarith [(Nat.cast_nonneg P.M : (0 : ℝ) ≤ P.M)]
    have h4 := mul_le_mul_of_nonneg_left hM (mul_nonneg hA hd.le)
    nlinarith
  have h_finite_79 := fun i => finite_support_and_sum_log_height hPL (z.val (f i))
  have h_le_2899 := fun l => finite_support_and_sum_log_height hPL (z.val (P.x (T l)))
  let S : Set (Place_1 F) := (⋃ i, Function.support fun w : Place_1 F => log⁺ (w.norm (z.val (f i)))) ∪
    ⋃ l, Function.support fun w : Place_1 F => log⁺ (w.norm (z.val (P.x (T l))))
  have h_finite_95 : S.Finite := (Set.finite_iUnion fun i => (h_finite_79 i).1).union (Set.finite_iUnion fun l => (h_le_2899 l).1)
  have h_mem_621 : Function.support c ⊆ S := by
    intro w hw
    by_contra h_loc_23872
    apply hw
    simp only [S, Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at h_loc_23872
    rw [hc w]
    simp [h_loc_23872.1, h_loc_23872.2]
  refine ⟨h_finite_95.subset h_mem_621, ?_⟩
  have h_finite_53 : ∀ i, (Function.support fun w : Place_1 F => log⁺ (w.norm (z.val (f i)))) ⊆ ↑h_finite_95.toFinset := by
    intro i; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hw⟩)
  have h_le_2334 : ∀ l, (Function.support fun w : Place_1 F => log⁺ (w.norm (z.val (P.x (T l))))) ⊆ ↑h_finite_95.toFinset := by
    intro l; rw [Set.Finite.coe_toFinset]
    intro w hw; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hw⟩)
  have h_mem_895 : Function.support c ⊆ ↑h_finite_95.toFinset := by rw [Set.Finite.coe_toFinset]; exact h_mem_621
  have s1 : ∑ w ∈ h_finite_95.toFinset, ∑ i, log⁺ (w.norm (z.val (f i))) = ∑ i, logHeight₁ (z.val (f i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← (h_finite_79 i).2, finsum_eq_sum_of_support_subset _ (h_finite_53 i)]
  have s2 : ∑ w ∈ h_finite_95.toFinset, ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) =
      ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [← (h_le_2899 l).2, finsum_eq_sum_of_support_subset _ (h_le_2334 l)]
  have hsplit : ∑ᶠ w, c w = ∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))) := by
    rw [finsum_eq_sum_of_support_subset c h_mem_895, ← s1, ← s2, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsplit]
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ r * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin r, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = r * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have h_le_1542 : r * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := prime_power_window_aux_bounds hS hf.2.1 hT.2.1 hT.2.2
  have hC : (r : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [h_arg_14139]; exact_mod_cast h_le_1542
  have h_le_6266 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have form_nonneg_of_mem : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ r * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((r : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg form_nonneg_of_mem hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC h_le_6266

end w_arith.LogarithmicHeights_1
