module
public import P.IntegralDifferentialBasis_M66931
public import P.EffectiveFormBoundMono_M83746
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights Real
open w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111 quot_of_size_mono val_eq_hom_of_mem residue_congr_mul specialize_mv_polynomial add_two_le_majorant_1
  maj_100 add_mul_le_iterate)

namespace lifted_basis_valuation_condition_1

theorem jacobian_eq_log_deriv_first {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) :
    P.der_117 (P.x ∘ T) = (∏ l, P.x (T l))⁻¹ := by
  have h : (Matrix.of fun i j => P.aev_100 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, hD i j, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [Pair.der_117, h, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem scale_error_le_fourth_pow {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) : P.n ≤ P.M + 1 := by
  have hinj : Function.Injective T := hP.2.1.injective.of_comp
  simpa using Fintype.card_le_of_injective T hinj

theorem auxiliary_index_card_le {G : ℕ → ℕ} (hG : Num_100 G) {g m n : ℕ} (hm : m ≤ g) (hn : n ≤ g + 1) : g + m * (n * 1) ≤ G g := by
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 g
  have h3 : m * (n * 1) ≤ g * (g + 1) := by rw [mul_one]; exact Nat.mul_le_mul hm hn
  nlinarith

theorem quot_of_size_of_admissible_index {G : ℕ → ℕ} (hG : Num_100 G) {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} (hf : height_pair_condition_1 g P T m k f) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) (i : Fin N) :
    Quo_100 (G g) P.x (f i) := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hf.2.2 i
  have height_bound_prod : Bounded_1 (P.n * 1) (∏ l, (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ)) := by
    have := bounded_finset_prod Finset.univ (fun l => (X (T l) : MvPolynomial (Fin (P.M + 1)) ℤ))
      fun l _ => degree_coeff_bound_variable (T l)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hden := mv_polynomial_mul_bounded_add hb (bounded_pow_1 height_bound_prod m)
  have hs : g + m * (P.n * 1) ≤ G g := auxiliary_index_card_le hG (by have := hf.2.1; omega)
    (by have := scale_error_le_fourth_pow hf.1; have := hf.1.1; omega)
  have hx0 : ∏ l, P.x (T l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => P.x_ne (T l)
  refine ⟨a, b * (∏ l, X (T l)) ^ m, effective_form_bound_mono (hs.trans' (by omega)) ha, effective_form_bound_mono hs hden, ?_, ?_⟩
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    exact mul_ne_zero analytic_polynomial_condition_of_special_linear (pow_ne_zero _ hx0)
  · simp only [map_mul, map_pow, map_prod, aeval_X]
    rw [← hab, jacobian_eq_log_deriv_first hD, inv_pow, div_inv_eq_mul]
    ring

theorem finite_support_and_sum_log_height (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (a : F) :
    (Function.support fun w : Place_1 F => log⁺ (w.norm a)).Finite ∧
      ∑ᶠ w : Place_1 F, log⁺ (w.norm a) = logHeight₁ a := by
  obtain ⟨hn, -, height_bound_prod, -, h_loc_19600⟩ := hPL F
  have h1 : ∀ w : Place_1 F, w.norm 1 = 1 := by
    intro w; cases w <;> simp [Place_1.norm]
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      convert Set.finite_empty
      ext w
      simp [((hn w 0 0).2.2.2.1).mpr rfl]
    · refine (height_bound_prod a ha).1.subset fun w hw => ?_
      intro h
      exact hw (by simp [show w.norm a = 1 from h])
  · have eva_108 : (![a, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    rw [logHeight₁_eq_logHeight, h_loc_19600 (Fin 2) ![a, 1] eva_108]
    refine finsum_congr fun w => ?_
    have hsup : (⨆ i : Fin 2, w.norm (![a, 1] i)) = max 1 (w.norm a) := by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp [h1]
      · exact max_le (Finite.le_ciSup_of_le 1 (by simp [h1])) (Finite.le_ciSup_of_le 0 (by simp))
    rw [hsup, posLog_eq_log_max_one ((hn w a a).2.2.1)]

theorem log_height_ratio_le_1 {F : Type} [Field F] [NumberField F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1)
    (l : Fin (M + 1)) : logHeight₁ (y l) ≤ logHeight y := by
  have h : (![y l, 1] : Fin 2 → F) = y ∘ ![l, 0] := by
    ext i; fin_cases i <;> simp [hy]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end lifted_basis_valuation_condition_1

open lifted_basis_valuation_condition_1 in
theorem logarithmic_height_valuation_condition : lifted_basis_valuation_condition_1 := by
  intro hPL G G' hL hS hQ g P T m k N f hf hD
  have hG := hL.1
  have hP := hf.1
  have exists_strip_exp_power : ∀ j, j ≤ 99 → G^[j] g ≤ G' g := fun j hj => (maj_100 hG hj g).trans (hL.2 g)
  have hg' : g ≤ G' g := by simpa using exists_strip_exp_power 0 (by norm_num)
  have h_le_5658 : G (G g) ≤ G' g := by simpa using exists_strip_exp_power 2 (by norm_num)
  have h_le_7478 : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_majorant_1 hG g)
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hxE : ∀ b, Alg_102 (G g) (P.x ∘ T) (P.x b) := fun b => alg_111 h_le_7478 (hP.2.2.1 b)
  have log_height_rat_cast_le_1 : ∀ x, Quo_100 (G g) P.x x → Alg_102 (G (G g)) (P.x ∘ T) x :=
    fun x hx => (hS.2.1 E (G g) (Fin (P.M + 1))).1 P.x x hxE hx
  have halg : ∀ i, Alg_102 (G' g) (P.x ∘ T) (f i) :=
    fun i => alg_111 h_le_5658 (log_height_rat_cast_le_1 _ (quot_of_size_of_admissible_index hG hf hD i))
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
    obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := quot_of_size_of_admissible_index hG hf hD i
    obtain ⟨h_loc_5200, hbv⟩ := specialize_mv_polynomial z P.x hxz b
    obtain ⟨-, hav⟩ := specialize_mv_polynomial z P.x hxz a
    have hinv : Quo_100 (G g) P.x (aeval P.x b)⁻¹ :=
      ⟨1, b, bounded_field_representation_one, hb, analytic_polynomial_condition_of_special_linear, by rw [map_one, mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear]⟩
    have h_loc_24839 : (aeval P.x b)⁻¹ ∈ z.A := hz _ (alg_111 h_le_5658 (log_height_rat_cast_le_1 _ hinv))
    have hfA : f i ∈ z.A := hz _ (halg i)
    have eva_108 : z.val (aeval P.x b) ≠ 0 := by
      intro h0
      have := residue_congr_mul z h_loc_5200 h_loc_24839
      rw [mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear, h_loc_14555, h0, zero_mul] at this
      exact one_ne_zero this
    refine ⟨a, b, ha, hb, by rwa [← hbv], ?_⟩
    rw [← hbv, ← hav, ← residue_congr_mul z h_loc_5200 hfA, hab]
  set H := logHeight (z.val ∘ P.x)
  have hH : 0 ≤ H := logHeight_nonneg _
  have hx1 : ∀ l, logHeight₁ (z.val (P.x l)) ≤ H := fun l => log_height_ratio_le_1 (z.val ∘ P.x) hy0 l
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_arg_3825
  set A : ℝ := ((G (G g) : ℕ) : ℝ) with h_arg_14139
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hf1 : ∀ i, logHeight₁ (z.val (f i)) ≤ A * (P.M + 1) * (d + H) := by
    intro i
    have h := hQ (G g) F (Fin (P.M + 1)) (fun l => z.val (P.x l)) (z.val (f i)) (hquot i)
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
  have hF : ∑ i, logHeight₁ (z.val (f i)) ≤ N * (A * (P.M + 1) * (d + H)) := by
    calc ∑ i, logHeight₁ (z.val (f i)) ≤ ∑ _i : Fin N, A * (P.M + 1) * (d + H) := Finset.sum_le_sum fun i _ => hf1 i
      _ = N * (A * (P.M + 1) * (d + H)) := by simp
  have hX : ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ P.n * H := by
    calc ∑ l, logHeight₁ (z.val (P.x (T l))) ≤ ∑ _l : Fin P.n, H := Finset.sum_le_sum fun l _ => hx1 (T l)
      _ = P.n * H := by simp
  have hn := scale_error_le_fourth_pow hP
  have hM : P.M ≤ g := by have := hP.1; omega
  have hN : m + k + N ≤ g := hf.2.1
  have h2 : ∀ x, x ≤ g + 2 → x ≤ G^[2] g := fun x hx =>
    hx.trans ((add_two_le_majorant_1 hG g).trans (maj_100 hG (by norm_num : 1 ≤ 2) g))
  have hA2 : G (G g) ≤ G^[2] g := le_of_eq rfl
  have a1 := (add_mul_le_iterate hG (h2 N (by omega)) hA2).2
  have a2 := (add_mul_le_iterate hG a1 ((h2 (P.M + 1) (by omega)).trans (maj_100 hG (by norm_num) g))).2
  have evr_100 := (add_mul_le_iterate hG (h2 2 (by omega)) (h2 m (by omega))).2
  have blm_100 := (add_mul_le_iterate hG evr_100 ((h2 P.n (by omega)).trans (maj_100 hG (by norm_num) g))).2
  have c1 := (add_mul_le_iterate hG a2 blm_100).1
  have h_le_1542 : N * G (G g) * (P.M + 1) + 2 * m * P.n ≤ G' g := c1.trans (exists_strip_exp_power 5 (by norm_num))
  have hC : (N : ℝ) * A * (P.M + 1) + 2 * m * P.n ≤ G' g := by rw [h_arg_14139]; exact_mod_cast h_le_1542
  have h_le_6266 : 0 ≤ d + H := by linarith
  have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
  have form_nonneg_of_mem : (0 : ℝ) ≤ 2 * m * P.n := by positivity
  calc (∑ i, logHeight₁ (z.val (f i)) + 2 * m * ∑ l, logHeight₁ (z.val (P.x (T l))))
      ≤ N * (A * (P.M + 1) * (d + H)) + 2 * m * (P.n * H) := add_le_add hF (mul_le_mul_of_nonneg_left hX hm0)
    _ ≤ ((N : ℝ) * A * (P.M + 1) + 2 * m * P.n) * (d + H) := by nlinarith [mul_nonneg form_nonneg_of_mem hd.le]
    _ ≤ G' g * (d + H) := mul_le_mul_of_nonneg_right hC h_le_6266

end w_arith.polynomial_submodule_integrality_condition
