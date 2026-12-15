module
public import P.UltrafilterBoxFamily_M11172
public import P.CompareCompatibleMatrixImages_M68711
public import P.ResidueCongrMul_M15138
public import P.AlgOfSizeMono_M13364
public import P.ArithmeticBoundsOfCommonScale_M97310
public import P.HeightBoundOfDegreewiseEstimate_M56592
public import P.CoordinateHeightNonneg_M26918
public import P.ResidueCongrMul_M72177

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace is_equivalent_abs_val
open NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

variable {G : ℕ → ℕ}

theorem lt_prime_power_window_2 (hG : Num_100 G) (x : ℕ) : x < G x :=
  calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G x := hG.2 x

theorem le_iterate_of_growth (hG : Num_100 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_prime_power_window_2 hG _).le

theorem add_le_iterate_succ_of_le_iterate_2 (hG : Num_100 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; have := lt_prime_power_window_2 hG (G^[i] b); omega

theorem maj_100 (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact (Monotone.iterate hG.1 i hb).trans (le_iterate_of_growth hG t _)

theorem add_mul_le_iterate (hG : Num_100 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  set X := G^[i] b
  have hsq : (X + 2) ^ 2 ≤ (X + 2) ^ (X + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (X + 2) ^ (X + 2) ≤ G^[i + 1] b := by rw [Function.iterate_succ_apply']; exact hG.2 X
  have hxy : x * y ≤ X * X := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

theorem iterate_le_majorant {G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := blo_104.2 b
  simp only [Function.iterate_one, jump_1] at h
  refine le_trans (maj_100 blo_104.1 ?_ le_rfl) h
  have := add_le_iterate_succ_of_le_iterate_2 blo_104.1 99 b
  omega

theorem zero_alg_of_size {τ R : Type} [CommRing R] (y : τ → R) {m : ℕ} (hm : 1 ≤ m) : Alg_102 m y 0 := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hm, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp only [Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_of_variable_or_constant {σ : Type} (m : ℕ) : Bounded_1 m (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one, Finset.sum_singleton, coeff_zero_one]
  exact Nat.one_le_two_pow


theorem effective_form_bound_mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem marked_coordinate_relation {Φ : ω.GeneratingPointData o ξ} {g g' : ℕ} (h : g ≤ g') (hΦ : Φ.homogeneous_chart_data g c U T) : Φ.homogeneous_chart_data g' c U T :=
  ⟨hΦ.1, hΦ.2.1.trans h, fun a b l => let ⟨q, hq, hq'⟩ := hΦ.2.2.1 a b l; ⟨q, effective_form_bound_mono h hq, hq'⟩,
    hΦ.2.2.2.1, hΦ.2.2.2.2.1, fun j => valuation_tuple_compatibility.alg_111 h (hΦ.2.2.2.2.2.1 j),
    fun l => ⟨valuation_tuple_compatibility.alg_111 h (hΦ.2.2.2.2.2.2 l).1, fun i => valuation_tuple_compatibility.alg_111 h ((hΦ.2.2.2.2.2.2 l).2 i)⟩⟩

theorem valuation_bound_of_nonzero_eval {τ R : Type} [CommRing R] [Nontrivial R] (w : τ → R) {m : ℕ} {p : MvPolynomial τ ℤ}
    (hp : Bounded_1 m p) : Quo_100 m w (aeval w p) :=
  ⟨p, 1, hp, bounded_of_variable_or_constant _, by simp, by simp⟩

end is_equivalent_abs_val

open NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 is_equivalent_abs_val

theorem absolute_value_equivalence : is_equivalent_abs_val := by
  intro G G' blo_104 hT h_loc_24806 h_le_986 hLP g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ h_loc_5482 ι' _ σ e h_loc_19962 hcard h_ne_zero_788 hNO F _ _ z
    hz V
  classical
  have hG : Num_100 G := blo_104.1
  set y := combine_selected_coordinates c U ξ T
  have hind : AlgebraicIndependent ℚ y := hΦ.2.2.2.2.1
  have hcg := hΦ.2.1
  have h_le_3059 : Fintype.card (U ⊕ T) ≤ g := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h1 := Finset.card_le_univ U
    have h2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at h2
    omega
  have hnle : Φ.n ≤ g := by
    have h := Φ.independent.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h
    omega
  have h_le_7653 : r + 1 ≤ g := by omega
  have h_le_1296 : Fintype.card γ ≤ g := by omega
  have h_loc_15676 : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => iterate_le_majorant blo_104 hi g
  have exists_strip_exp_power : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have h_loc_20176 : ∀ m a, m ≤ G' g → Alg_102 m y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := fun m a hm ha =>
    hz a (valuation_tuple_compatibility.alg_111 hm ha)
  obtain ⟨S₀, h_arg_1882, h_loc_5334⟩ := MonomialCount.exists_finset_cover_bounded_algebraic_elements hG y hind (G g)
    (h_le_3059.trans (by simpa using le_iterate_of_growth hG 1 g))
  let S : Finset K := S₀.filter fun u => Alg_102 (G g) y u
  have h_mem_1565 : ∀ u, Alg_102 (G g) y u → u ∈ S := fun u hu => Finset.mem_filter.2 ⟨h_loc_5334 u hu, hu⟩
  have h_le_2444 : S.card ≤ G^[4] g :=
    (Finset.card_filter_le _ _).trans (h_arg_1882.trans (le_of_eq (Function.iterate_succ_apply G 3 g).symm))
  let s : Fin (r + 1) → ι' → K := fun b i => aeval (fun l => ξ l / ξ b) (σ i)
  let c' : γ → K := fun j => algebraMap k K (c j)
  let E : FinitelyIndexedField := valuation_tuple_compatibility.chart_indexed_field hΦ
  let m₂ : ℕ := G^[6] g
  let g₁ : ℕ := G^[8] g
  let h_loc_6281 : Fin (r + 1) → ι' → Fin (r + 1) ⊕ ι' ⊕ (S × Fin Φ.n) → K := fun b i₀ =>
    Sum.elim (fun l => ξ l / ξ b) (Sum.elim (fun i => s b i / s b i₀) fun p => Φ.D p.2 p.1.1 / p.1.1)
  have h_loc_24765 : ∀ l, Alg_102 g y (ξ l) := fun l => (hΦ.2.2.2.2.2.2 l).1
  have h_loc_84 : ∀ b, ξ b ≠ 0 → ∀ l, Alg_102 (G g) y (ξ l / ξ b) := fun b hb l =>
    valuation_tuple_compatibility.alg_of_size_selected_ratio hT hΦ hb l
  have hss : ∀ b, ξ b ≠ 0 → ∀ i, Alg_102 (G^[2] g) y (s b i) := fun b hb i => by
    simpa using valuation_tuple_compatibility.alg_of_size_normalized_eval hT hG hΦ hb (h_ne_zero_788 i)
  have h_mem_1466 : Pol_100.integral_subfield_condition_1 G := hT.1.1
  have h_mem_1493 : ∀ b, ξ b ≠ 0 → ∀ i, Alg_102 (G^[3] g) y (s b i)⁻¹ := fun b hb i => by
    have h := (h_mem_1466 E (G^[2] g) (s b i) (s b i) (hss b hb i) (hss b hb i)).2.2.2.1
    rw [exists_strip_exp_power] at h; exact h
  have hquot : ∀ b, ξ b ≠ 0 → ∀ i i₀, Alg_102 (G^[4] g) y (s b i / s b i₀) := fun b hb i i₀ => by
    have h := (h_mem_1466 E (G^[3] g) (s b i) (s b i₀)⁻¹
      (valuation_tuple_compatibility.alg_111 (maj_100 hG (by norm_num) le_rfl) (hss b hb i)) (h_mem_1493 b hb i₀)).2.1
    rw [exists_strip_exp_power] at h
    rw [div_eq_mul_inv]; exact h
  have hc' : ∀ j, Alg_102 g y (c' j) := fun j => valuation_tuple_compatibility.alg_of_size_of_bounded_root hΦ j
  have h_loc_4808 : Pol_100.integral_extension_condition_1 G := hT.1.2.2.2.2.2.2.2.1
  have h_le_7478 : g ≤ G g := (lt_prime_power_window_2 hG g).le
  have h_loc_14607 : ∀ u ∈ S, ∀ i, Alg_102 (G^[3] g) y (Φ.D i u / u) := fun u hu i => by
    have h_subset_95 : Alg_102 (G g) y u := (Finset.mem_filter.1 hu).2
    let D : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ
    have map_product_le_add_degree_1 : E.Inv_100 (G g) fun j => D (E.y j) := by
      refine ⟨h_le_3059.trans h_le_7478, h_le_3059.trans h_le_7478, ?_⟩
      rintro (j | t)
      · show Alg_102 (G g) y (Φ.D i (algebraMap k K (c j)))
        rw [Derivation.map_algebraMap]
        exact zero_alg_of_size y ((Nat.zero_le g).trans_lt (lt_prime_power_window_2 hG g))
      · exact valuation_tuple_compatibility.alg_111 h_le_7478 ((hΦ.2.2.2.2.2.2 t).2 i)
    have hD : Alg_102 (G (G g)) y (Φ.D i u) := h_loc_4808 E (G g) D u map_product_le_add_degree_1 h_subset_95
    have hinv : Alg_102 (G (G g)) y u⁻¹ := (h_mem_1466 E (G g) u u h_subset_95 h_subset_95).2.2.2.1
    have h := (h_mem_1466 E (G (G g)) _ _ hD hinv).2.1
    rw [div_eq_mul_inv]; exact h
  have hm₂ : ∀ i ≤ 6, G^[i] g ≤ m₂ := fun i hi => maj_100 hG hi le_rfl
  have h_loc_246 : E.Inv_100 m₂ c' :=
    ⟨h_le_3059.trans (hm₂ 0 (by norm_num)), h_le_1296.trans (hm₂ 0 (by norm_num)),
      fun j => valuation_tuple_compatibility.alg_111 (hm₂ 0 (by norm_num)) (hc' j)⟩
  have h_ne_zero_1016 : ∀ b, ξ b ≠ 0 → ∀ i₀, E.Inv_100 m₂ (h_loc_6281 b i₀) := by
    intro b hb i₀
    refine ⟨h_le_3059.trans (hm₂ 0 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have h5 : ∀ x ≤ G^[4] g, x ≤ G^[5] g := fun x hx => hx.trans (maj_100 hG (by norm_num) le_rfl)
      have h_le_4488 : g ≤ G^[4] g := le_iterate_of_growth hG 4 g
      have hSn : S.card * Φ.n ≤ G^[5] g := (add_mul_le_iterate hG h_le_2444 (hnle.trans h_le_4488)).2
      have h2 : r + 1 + Fintype.card ι' ≤ G^[5] g := (add_mul_le_iterate hG (h_le_7653.trans h_le_4488) (hcard.trans h_le_4488)).1
      have abv_100 : r + 1 + Fintype.card ι' + S.card * Φ.n ≤ G^[6] g := (add_mul_le_iterate hG h2 hSn).1
      omega
    · rintro (l | i | p)
      · exact valuation_tuple_compatibility.alg_111 (hm₂ 1 (by norm_num)) (h_loc_84 b hb l)
      · exact valuation_tuple_compatibility.alg_111 (hm₂ 4 (by norm_num)) (hquot b hb i i₀)
      · exact valuation_tuple_compatibility.alg_111 (hm₂ 3 (by norm_num)) (h_loc_14607 p.1.1 p.1.2 p.2)
  have hgen : ∀ a : k, algebraMap k K a ∈ gen c' := by
    intro a
    have ha : a ∈ gen c := by rw [hΦ.1]; exact IntermediateField.mem_top
    have h := (IntermediateField.mem_map (gen c) (f := (algebraMap k K).toRatAlgHom)).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at h
    exact h
  have hint : ∀ b (hb : ξ b ≠ 0) i₀, s b i₀ ≠ 0 → ∀ O : ValuationSubring K, (∀ a ∈ gen c', a ∈ O) →
      (∀ q, h_loc_6281 b i₀ q ∈ O) → (s b i₀)⁻¹ ∈ O := by
    intro b hb i₀ hs O h_mem_1318 h_mem_1530
    by_contra hf
    have hk : ∀ a, algebraMap k K a ∈ O := fun a => h_mem_1318 _ (hgen a)
    have h_loc_7349 : s b i₀ ∈ O := by
      rcases O.mem_or_inv_mem (s b i₀)⁻¹ with h | h
      · exact absurd h hf
      · simpa using h
    have hlt : O.valuation (s b i₀) < 1 := by
      rcases ((O.valuation_le_one_iff _).2 h_loc_7349).lt_or_eq with h | h
      · exact h
      · exfalso; apply hf
        rw [← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h_lt_1157 : ∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1 := fun i => by
      have hq : O.valuation (s b i / s b i₀) ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_1530 (Sum.inr (Sum.inl i)))
      have he : aeval (fun l => ξ l / ξ b) (σ i) = (s b i / s b i₀) * s b i₀ := by rw [div_mul_cancel₀ _ hs]
      rw [he, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) hlt
    obtain ⟨u, i, hu, hnot⟩ := hLP g γ k c r ι ρ hρ ω K o ξ Φ U T hΦ h_loc_5482 ι' σ h_ne_zero_788 hNO O b hk hb
      (fun l => h_mem_1530 (Sum.inl l)) h_lt_1157
    exact hnot (h_mem_1530 (Sum.inr (Sum.inr (⟨u, h_mem_1565 u hu⟩, i))))
  have h_loc_11784 : quot_of_size_height_bound G := hT.2.2.2.2.2.1
  obtain ⟨ν, h_loc_14326, hν, h_arg_9273⟩ := AbsoluteHeight.bounded_denominator_specialization hG h_loc_11784 (G m₂) c' z
    (fun j => (h_loc_20176 g _ (by simpa using h_loc_15676 0 (by norm_num)) (hc' j)).1)
    (fun bp polynomial_estimate_of_embedding_weights eva_108 => (h_loc_20176 _ _ (show G (G (G^[6] g)) ≤ G' g by rw [exists_strip_exp_power, exists_strip_exp_power]; exact h_loc_15676 8 (by norm_num))
      ((hT.1.2.1 E (G m₂) γ).1 c' (aeval c' bp) (fun l => valuation_tuple_compatibility.alg_111
        ((hm₂ 0 (by norm_num)).trans (lt_prime_power_window_2 hG _).le) (hc' l))
        (valuation_bound_of_nonzero_eval c' polynomial_estimate_of_embedding_weights))).2 eva_108)
  let B : Type := Option {β : K × Fin Φ.n // Alg_102 g₁ y β.1 ∧ Φ.D β.2 β.1 ≠ 0}
  let h_loc_12167 : B → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)
  have h_mem_2091 : ∀ v : AbsoluteValue F ℝ, ∃ β : B, 1 ≤ v (h_loc_12167 β) ∧
      ∀ u ∈ S, ∀ i, v (z.val (Φ.D i u / u)) ≤ v (h_loc_12167 β) := by
    intro v
    let InseparableResidueComparison : Finset (K × Fin Φ.n) := (S ×ˢ Finset.univ).filter fun p => Φ.D p.2 p.1 ≠ 0
    have h_loc_3566 : ∀ u ∈ S, ∀ i, Φ.D i u ≠ 0 → (u, i) ∈ InseparableResidueComparison := fun u hu i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, hi⟩
    have house_zero_2 : ∀ u i, Φ.D i u = 0 → v (z.val (Φ.D i u / u)) = 0 := fun u i h => by
      rw [h, zero_div, AffineRatioCover.MultiplicativeMajorantFamily.place_val_zero, map_zero]
    by_cases hP : ∃ p ∈ InseparableResidueComparison, 1 ≤ v (z.val (Φ.D p.2 p.1 / p.1))
    · obtain ⟨p, hp, hp1⟩ := hP
      obtain ⟨q, hq, h_loc_19374⟩ := Finset.exists_max_image InseparableResidueComparison (fun p => v (z.val (Φ.D p.2 p.1 / p.1))) ⟨p, hp⟩
      have h_mem_1460 := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      refine ⟨some ⟨q, valuation_tuple_compatibility.alg_111 (le_iterate_of_growth hG 7 (G g)) (Finset.mem_filter.1 h_mem_1460).2,
        (Finset.mem_filter.1 hq).2⟩, (hp1.trans (h_loc_19374 p hp)), fun u hu i => ?_⟩
      by_cases h_loc_20039 : Φ.D i u = 0
      · rw [house_zero_2 u i h_loc_20039]; exact (zero_le_one.trans hp1).trans (h_loc_19374 p hp)
      · exact h_loc_19374 (u, i) (h_loc_3566 u hu i h_loc_20039)
    · push_neg at hP
      refine ⟨none, by simp [h_loc_12167], fun u hu i => ?_⟩
      have h1 : v (h_loc_12167 none) = 1 := by simp [h_loc_12167]
      rw [h1]
      by_cases h_loc_20039 : Φ.D i u = 0
      · rw [house_zero_2 u i h_loc_20039]; exact zero_le_one
      · exact (hP (u, i) (h_loc_3566 u hu i h_loc_20039)).le
  choose pick h_arg_617 h_arg_13984 using h_mem_2091
  have hlo_102 : ∀ v : AbsoluteValue F ℝ,
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (G m₂) + Real.log (ν v) + G m₂ * Real.log (v (h_loc_12167 (pick v))) ∧
      (IsNonarchimedean v → Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        Real.log (ν v) + G m₂ * Real.log (v (h_loc_12167 (pick v)))) := by
    intro v
    set μ := v (h_loc_12167 (pick v)) with h_arg_5160
    have hμ1 : 1 ≤ μ := h_arg_617 v
    have h_loc_1210 : (1 : ℝ) ≤ G m₂ := by exact_mod_cast (Nat.zero_le m₂).trans_lt (lt_prime_power_window_2 hG m₂)
    have h_loc_5018 : 0 ≤ Real.log μ := Real.log_nonneg hμ1
    have h_loc_19546 : 0 ≤ Real.log (ν v) := Real.log_nonneg (h_loc_14326 v)
    have h_le_7296 : 0 ≤ Real.log (G m₂) := Real.log_nonneg h_loc_1210
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have bounded_field_representation_one : z.val (ξ o) = 1 := by rw [Φ.reindex_auxiliary_polynomial.2.1]; exact AffineRatioCover.MultiplicativeMajorantFamily.val_100 z
    have analytic_polynomial_condition_of_special_linear : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [bounded_field_representation_one, h, map_zero, map_one] at this
      linarith
    have h_mem_1352 : ξ b ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by rw [h]; exact AffineRatioCover.MultiplicativeMajorantFamily.place_val_zero z)
    have hg' : g ≤ G' g := by simpa using h_loc_15676 0 (by norm_num)
    have h_mem_2432 : ξ b ∈ z.A := (h_loc_20176 g _ hg' (h_loc_24765 b)).1
    have hsA : ∀ i, s b i ∈ z.A := fun i => (h_loc_20176 _ _ (h_loc_15676 2 (by norm_num)) (hss b h_mem_1352 i)).1
    have h_loc_19620 : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
      le_antisymm (ciSup_le fun l => hbmax l (Finset.mem_univ _)) (le_ciSup (f := fun l => v (z.val (ξ l))) (Finite.bddAbove_range _) b)
    have com_102 : ∀ i, v (z.val (aeval ξ (σ i))) = v (z.val (s b i)) * v (z.val (ξ b)) ^ e := fun i => by
      rw [subextension_degree_bound_2.aeval_eq_coordinate_mul_pow σ (h_loc_19962 i) h_mem_1352]
      show v (z.val (s b i * ξ b ^ e)) = _
      rw [AffineRatioCover.MultiplicativeMajorantFamily.residue_congr_mul z (hsA i) (pow_mem h_mem_2432 e), AffineRatioCover.MultiplicativeMajorantFamily.valuation_bound_of_curve_expansion z h_mem_2432, map_mul, map_pow]
    have h_lt_1269 : 0 < v (z.val (ξ b)) ^ e := pow_pos (v.pos analytic_polynomial_condition_of_special_linear) e
    have h_loc_5629 : Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) =
        Real.log (⨆ i, v (z.val (s b i)))⁻¹ := by
      rw [h_loc_19620, show (⨆ i, v (z.val (aeval ξ (σ i)))) = (⨆ i, v (z.val (s b i))) * v (z.val (ξ b)) ^ e by
        rw [Real.iSup_mul_of_nonneg h_lt_1269.le]; exact iSup_congr com_102]
      rw [div_mul_cancel_right₀ h_lt_1269.ne']
    rw [h_loc_5629]
    by_cases eva_108 : ∃ i, z.val (s b i) ≠ 0
    swap
    · push_neg at eva_108
      have h0 : (⨆ i, v (z.val (s b i))) = 0 := by
        simp only [eva_108, map_zero]; exact Real.iSup_const_zero
      rw [h0, inv_zero, Real.log_zero]
      constructor
      · positivity
      · intro _; positivity
    obtain ⟨i₁, hi₁⟩ := eva_108
    haveI : Nonempty ι' := ⟨i₁⟩
    obtain ⟨i₀, -, h_arg_10614⟩ := Finset.exists_max_image Finset.univ (fun i => v (z.val (s b i))) Finset.univ_nonempty
    have hs0 : z.val (s b i₀) ≠ 0 := fun h => by
      have := h_arg_10614 i₁ (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hi₁ (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
    have hsK : s b i₀ ≠ 0 := fun h => hs0 (by rw [h]; exact AffineRatioCover.MultiplicativeMajorantFamily.place_val_zero z)
    have h_loc_12097 : (⨆ i, v (z.val (s b i))) = v (z.val (s b i₀)) :=
      le_antisymm (ciSup_le fun i => h_arg_10614 i (Finset.mem_univ _)) (le_ciSup (f := fun i => v (z.val (s b i))) (Finite.bddAbove_range _) i₀)
    have hfA : (s b i₀)⁻¹ ∈ z.A := (h_loc_20176 _ _ (h_loc_15676 3 (by norm_num)) (h_mem_1493 b h_mem_1352 i₀)).1
    have h_loc_2504 : z.val (s b i₀)⁻¹ = (z.val (s b i₀))⁻¹ := (AffineRatioCover.MultiplicativeMajorantFamily.map_inv_of_mem z (hsA i₀) hfA hsK).1
    have hylt : ∀ q, v (z.val (h_loc_6281 b i₀ q)) ≤ μ := by
      rintro (l | i | p)
      · refine le_trans ?_ hμ1
        have h_loc_10252 : ξ l / ξ b ∈ z.A := (h_loc_20176 _ _ (h_loc_15676 1 (by norm_num)) (by simpa using h_loc_84 b h_mem_1352 l)).1
        have h := AffineRatioCover.MultiplicativeMajorantFamily.residue_congr_mul z h_loc_10252 h_mem_2432
        rw [div_mul_cancel₀ _ h_mem_1352] at h
        have hl := hbmax l (Finset.mem_univ _)
        show v (z.val (ξ l / ξ b)) ≤ 1
        rw [h, map_mul] at hl
        nlinarith [v.pos analytic_polynomial_condition_of_special_linear, v.nonneg (z.val (ξ l / ξ b))]
      · refine le_trans ?_ hμ1
        show v (z.val (s b i / s b i₀)) ≤ 1
        rw [div_eq_mul_inv, AffineRatioCover.MultiplicativeMajorantFamily.residue_congr_mul z (hsA i) hfA, h_loc_2504, map_mul, map_inv₀]
        rw [mul_inv_le_iff₀ (v.pos hs0), one_mul]
        exact h_arg_10614 i (Finset.mem_univ _)
      · exact h_arg_13984 v p.1.1 p.1.2 p.2
    have h_loc_21879 : point_preserves_bounded_nonvanishing (G m₂) E.y z := fun a ha => hz a (valuation_tuple_compatibility.alg_111 (by
      rw [← Function.iterate_succ_apply' G 6 g]; exact h_loc_15676 7 (by norm_num)) ha)
    have h_loc_6793 := h_loc_24806 E m₂ γ _ c' (h_loc_6281 b i₀) (s b i₀)⁻¹ h_loc_246 (h_ne_zero_1016 b h_mem_1352 i₀)
      (valuation_tuple_compatibility.alg_111 (maj_100 hG (by norm_num) le_rfl) (h_mem_1493 b h_mem_1352 i₀))
      (hint b h_mem_1352 i₀ hsK) F z h_loc_21879 v μ (ν v) hμ1 (h_loc_14326 v) hylt (fun a ha h_le_6884 => hν v a ha h_le_6884)
    have h_loc_15643 : 0 < v (z.val (s b i₀)⁻¹) := by rw [h_loc_2504]; exact v.pos (inv_ne_zero hs0)
    have hinv : Real.log (⨆ i, v (z.val (s b i)))⁻¹ = Real.log (v (z.val (s b i₀)⁻¹)) := by
      rw [h_loc_12097, h_loc_2504, map_inv₀]
    rw [hinv]
    have h_lt_965 : 0 < μ ^ G m₂ := pow_pos (by linarith) _
    constructor
    · calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (G m₂ * ν v * μ ^ G m₂) := Real.log_le_log h_loc_15643 h_loc_6793.1
        _ = _ := by
          rw [Real.log_mul (ne_of_gt (mul_pos (by linarith) (by linarith [h_loc_14326 v]))) h_lt_965.ne',
            Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith [h_loc_14326 v])), Real.log_pow]
    · intro hna
      calc Real.log (v (z.val (s b i₀)⁻¹)) ≤ Real.log (ν v * μ ^ G m₂) := Real.log_le_log h_loc_15643 (h_loc_6793.2 hna)
        _ = _ := by rw [Real.log_mul (ne_of_gt (by linarith [h_loc_14326 v])) h_lt_965.ne', Real.log_pow]
  have hΦ₁ : Φ.homogeneous_chart_data g₁ c U T := marked_coordinate_relation (le_iterate_of_growth hG 8 g) hΦ
  have h_loc_15432 : point_preserves_bounded_nonvanishing (G g₁) y z := fun a ha => hz a (valuation_tuple_compatibility.alg_111 (by
    rw [← Function.iterate_succ_apply' G 8 g]; exact h_loc_15676 9 (by norm_num)) ha)
  let a : InfinitePlace F → B := fun v => pick v.1
  let b' : FinitePlace F → B := fun w => if w ∈ V then pick w.1 else none
  have hframe := h_le_986 g₁ γ k c r ι ρ hρ ω K o ξ Φ U T hΦ₁ F z h_loc_15432 a b'
  have h_loc_15267 : ∑ v : InfinitePlace F, v.mult * Real.log (v.1 (h_loc_12167 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (h_loc_12167 (pick w.1))) - ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
      adelic_height (B := B) h_loc_12167 (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1) a b' := by
    have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
      Real.log_natCast_nonneg _
    unfold adelic_height
    rw [finsum_eq_sum_of_support_subset _ (s := V) (fun w hw => by
      by_contra hV
      apply hw
      have h1 : w (1 : F) = 1 := AbsoluteValue.map_one w.1
      have hV' : w ∉ V := fun h => hV (Finset.mem_coe.2 h)
      simp [b', hV', h_loc_12167, h1])]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    refine add_le_add (le_of_eq rfl) (Finset.sum_le_sum fun w hw => ?_)
    simp only [b', if_pos hw]
    have h_loc_10132 : Real.log (w.1 (h_loc_12167 (pick w.1))) = Real.log (w (h_loc_12167 (pick w.1))) := rfl
    split_ifs
    · exact le_rfl
    · linarith [hN w]
  have h_loc_13197 : ∀ w : FinitePlace F, IsNonarchimedean w.1 := fun w x y => FinitePlace.add_le w x y
  have h_loc_17797 : finite_place_height e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (h_loc_12167 (pick v.1)))) +
      ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (h_loc_12167 (pick w.1)))) := by
    unfold finite_place_height
    exact add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hlo_102 v.1).1 (by positivity))
      (Finset.sum_le_sum fun w _ => (hlo_102 w.1).2 (h_loc_13197 w))
  have h_loc_2456 : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (G m₂) + Real.log (ν v.1) +
        G m₂ * Real.log (v.1 (h_loc_12167 (pick v.1)))) =
      (∑ v : InfinitePlace F, (v.mult : ℝ)) * Real.log (G m₂) + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (ν v.1) +
        G m₂ * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (h_loc_12167 (pick v.1))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ w ∈ V, (Real.log (ν w.1) + G m₂ * Real.log (w.1 (h_loc_12167 (pick w.1)))) =
      ∑ w ∈ V, Real.log (ν w.1) + G m₂ * ∑ w ∈ V, Real.log (w.1 (h_loc_12167 (pick w.1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hν' := h_arg_9273 V
  have h_loc_1738 : ∑ j, logHeight₁ (z.val (c' j)) = ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) := rfl
  have hgd : g ≤ g + finrank ℚ F := Nat.le_add_right _ _
  have n1 : G m₂ ≤ G' g := by rw [exists_strip_exp_power]; exact h_loc_15676 7 (by norm_num)
  have h_loc_7131 : G m₂ = G^[7] g := exists_strip_exp_power 6
  have h_le_7170 : G^[3] (G m₂ + Fintype.card γ) ≤ G^[11] g := by
    have h_loc_9582 : G m₂ + Fintype.card γ ≤ G^[8] g :=
      (add_mul_le_iterate hG h_loc_7131.le (h_le_1296.trans (le_iterate_of_growth hG 7 g))).1
    have := Monotone.iterate hG.1 3 h_loc_9582
    rwa [← Function.iterate_add_apply] at this
  have power_growth_estimate_of_le_pow : G m₂ * (g + 1) ≤ g₁ + 1 := by
    have := (add_mul_le_iterate hG h_loc_7131.le ((lt_prime_power_window_2 hG g).trans_le (maj_100 hG (i := 1) (by norm_num) le_rfl))).2
    exact this.trans (Nat.le_succ _)
  have polynomial_bound_by_sixth_power : G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) ≤ G' g := by
    have h_le_5800 : G g₁ = G^[9] g := exists_strip_exp_power 8
    have hp : G m₂ * G g₁ ≤ G^[10] g :=
      (add_mul_le_iterate hG (h_loc_7131.le.trans (maj_100 hG (by norm_num) le_rfl)) h_le_5800.le).2
    have := (add_mul_le_iterate hG (hp.trans (maj_100 hG (by norm_num) le_rfl)) h_le_7170).1
    exact this.trans (h_loc_15676 12 (by norm_num))
  have eight_mul_sq_le_add_three_cube : finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) ≤
      G' (g + finrank ℚ F) := by
    set b := g + finrank ℚ F
    have up : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun h hij =>
      h.trans (maj_100 hG hij le_rfl)
    have gb : ∀ i, G^[i] g ≤ G^[i] b := fun i => maj_100 hG le_rfl hgd
    have hdb : ∀ i, finrank ℚ F ≤ G^[i] b := fun i => (Nat.le_add_left _ _).trans (le_iterate_of_growth hG i b)
    have h_measurable_43 : G m₂ ≤ G^[7] b := h_loc_7131.le.trans (gb 7)
    have x1 : finrank ℚ F * G m₂ ≤ G^[8] b := (add_mul_le_iterate hG (hdb 7) h_measurable_43).2
    have deformed_anticommutator : G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F ≤ G^[12] b :=
      (add_mul_le_iterate hG (h_le_7170.trans (gb 11)) (hdb 11)).2
    have hs : g₁ + finrank ℚ F ≤ G^[9] b := (add_mul_le_iterate hG (gb 8) (hdb 8)).1
    have h_le_7418 : G (g₁ + finrank ℚ F) ≤ G^[10] b := by
      exact (hG.1 hs).trans_eq (Function.iterate_succ_apply' G 9 b).symm
    have cubic_parameter_bound : G m₂ * G (g₁ + finrank ℚ F) ≤ G^[11] b := (add_mul_le_iterate hG (up h_measurable_43 (by norm_num)) h_le_7418).2
    have h_loc_9940 := (add_mul_le_iterate hG (up x1 (by norm_num)) deformed_anticommutator).1
    have h_loc_20328 := (add_mul_le_iterate hG h_loc_9940 (up cubic_parameter_bound (by norm_num))).1
    exact h_loc_20328.trans (iterate_le_majorant blo_104 (by norm_num) b)
  unfold HomogeneousCoefficientSystem.system_height at hframe ⊢
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have h_le_5420 : 0 ≤ logHeight fun l => z.val (ξ l) := logHeight_nonneg _
  have h_le_3919 : 0 ≤ ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l) := HomogeneousCoefficientSystem.coordinate_height_nonneg ω _
  have h_le_4751 : 0 ≤ ∑ j, logHeight₁ (z.val (algebraMap k K (c j))) :=
    Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_loc_19944 : 0 ≤ ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_loc_8195 : (0 : ℝ) ≤ G m₂ := Nat.cast_nonneg _
  have h_le_3134 : Real.log (G m₂) ≤ G m₂ := (Real.log_le_sub_one_of_pos (by
    exact_mod_cast (Nat.zero_le m₂).trans_lt (lt_prime_power_window_2 hG m₂))).trans (by linarith)
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have analytic_geometry : (0 : ℝ) ≤ (G^[3] (G m₂ + Fintype.card γ) : ℕ) := Nat.cast_nonneg _
  have h_le_405 := h_loc_15267.trans hframe
  have r1 : (finrank ℚ F : ℝ) * Real.log (G m₂) ≤ finrank ℚ F * G m₂ * (1 + Real.log |(discr F : ℝ)|) := by
    exact (mul_le_mul_of_nonneg_left h_le_3134 has_matrix_derivative_at_ratio).trans (le_mul_of_one_le_right (mul_nonneg has_matrix_derivative_at_ratio h_loc_8195) hL)
  have r2 : (G m₂ : ℝ) * (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v.1 (h_loc_12167 (pick v.1))) +
      ∑ w ∈ V, Real.log (w.1 (h_loc_12167 (pick w.1)))) ≤ G m₂ * ((1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) +
      G g₁ * ((ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) +
      G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) +
      ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) :=
    mul_le_mul_of_nonneg_left (by linarith) h_loc_8195
  have add_le_mul_add_div : ((finrank ℚ F * G m₂ + G^[3] (G m₂ + Fintype.card γ) * finrank ℚ F + G m₂ * G (g₁ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (by exact_mod_cast eight_mul_sq_le_add_three_cube) (by linarith)
  have mul_pow_add_sq_le : (G m₂ : ℝ) * (1 / ((g₁ : ℝ) + 1)) * (logHeight fun l => z.val (ξ l)) ≤ 1 / ((g : ℝ) + 1) * (logHeight fun l => z.val (ξ l)) := by
    refine mul_le_mul_of_nonneg_right ?_ h_le_5420
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast power_growth_estimate_of_le_pow
  have polynomial_comparison : ((G m₂ * G g₁ + G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * ((ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) ≤ G' g * ((ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l)) + ∑ j, logHeight₁ (z.val (algebraMap k K (c j)))) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast polynomial_bound_by_sixth_power) (by linarith)
  have diff_integral_of_matrix_bounds : (G m₂ : ℝ) * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ G' g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) h_loc_19944
  have differential_comparison : ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F ≤
      ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
    exact le_mul_of_one_le_right (mul_nonneg analytic_geometry has_matrix_derivative_at_ratio) hL
  have valuation_data_of_base : (0 : ℝ) ≤ ((G^[3] (G m₂ + Fintype.card γ) : ℕ) : ℝ) * (ω.filtered_finite_place_log_norm_sum fun l => z.val (ξ l)) := mul_nonneg analytic_geometry h_le_3919
  push_cast at add_le_mul_add_div polynomial_comparison
  rw [h_loc_1738] at hν'
  rw [hA, hB, h_loc_2456] at h_loc_17797
  linarith [h_loc_17797, hν', r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base]

end Corollaries_1.LogCotangent_1
