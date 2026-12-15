module
public import P.ExistsRatioOfLinearCombinations_M04434
public import P.EvalMonomialAddSingleSum_M85668

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open MvPolynomial Filter Topology

namespace DifferentialCoordinateSystem

variable [Algebra base_field ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra base_field E] {x : Der_100 g M → E} {J : Type} {z : J → Fin g → ℂ}

def selected_monomial_transform (hM : 0 < M) (D : ℕ) (P : MvPolynomial (Der_100 g M) base_field) :
    MvPolynomial (Der_100 g M) base_field :=
  reindex_polynomial_by_degree (fun _ => ()) (fun _ : Unit => standard_derivation_conditions hM) (fun _ => D) P

theorem aeval_homogenized_polynomial_1 {K : Type} [Field K] [Algebra base_field K] (D : ℕ) (P : MvPolynomial (Der_100 g M) base_field)
    (hD : P.totalDegree ≤ D) :
    (∀ y : Der_100 g M → K, y (standard_derivation_conditions hM) ≠ 0 → aeval y (selected_monomial_transform hM D P) =
      y (standard_derivation_conditions hM) ^ D * aeval (fun c => y c / y (standard_derivation_conditions hM)) P) ∧
    (selected_monomial_transform hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := polynomial_substitution_holds (Der_100 g M) Unit base_field K (fun _ => ())
    (fun _ => standard_derivation_conditions hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (support_weight_le_total_degree _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem laurent_aeval_eq_zero_iff (hx : period_coordinate_condition τ hM x) (hz : theta_parameter_condition_1 M τ z)
    (h0 : ∀ j, the_102 M τ (z j) (standard_derivation_conditions hM) ≠ 0) (j : J)
    (P : MvPolynomial (Der_100 g M) base_field) :
    aeval x P = 0 ↔ aeval (evaluation_coordinate hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := aeval_homogenized_polynomial_1 (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := aeval_homogenized_polynomial_1 (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (selected_monomial_transform hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [mem_period_ideal_iff, hx1] at hrel
  have h_loc_114 := hC (fun c => the_102 M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [h_loc_114] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (selected_monomial_transform hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, period_derivative_value] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, period_derivative_value]
      rw [h_loc_114]
      exact mul_eq_zero_of_right _ h

theorem evaluation_commutes_with_aeval (hx : period_coordinate_condition τ hM x) (hz : theta_parameter_condition_1 M τ z)
    (h0 : ∀ j, the_102 M τ (z j) (standard_derivation_conditions hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[base_field] ℂ, ∀ P : MvPolynomial (Der_100 g M) base_field, ev (aeval x P) = aeval (evaluation_coordinate hM τ (z j)) P :=
  exists_evaluation_of_ker_eq x hx.1 _ (laurent_aeval_eq_zero_iff hx hz h0 j)

theorem bounded_power_series_sum_of_eval_eq (hx : period_coordinate_condition τ hM x) {w : Fin g → ℂ}
    (hw : the_102 M τ w (standard_derivation_conditions hM) ≠ 0) {ev : E →ₐ[base_field] ℂ}
    (exi_115 : ∀ P : MvPolynomial (Der_100 g M) base_field, ev (aeval x P) = aeval (evaluation_coordinate hM τ w) P) : BoundedPowerSeriesSum τ x w ev := by
  unfold BoundedPowerSeriesSum embedded_coordinate_condition
  refine ⟨the_102 M τ w (standard_derivation_conditions hM), funext fun c => ?_⟩
  have := exi_115 (X c)
  rw [aeval_X, aeval_X] at this
  show _ = the_102 M τ w (standard_derivation_conditions hM) * ev (x c)
  rw [this, evaluation_coordinate]
  field_simp

theorem theta_relation_of_dense_range (hx : period_coordinate_condition τ hM x) (hτ : NonvanishingHolomorphicLift τ)
    (eva_108 : ∀ w, the_102 M τ w ≠ 0) (h_loc_17519 : DenseRange (eve_101 τ))
    (hd : ∀ c : Der_100 g M, Differentiable ℂ fun w => the_102 M τ w c)
    [Fintype J] [DecidableEq J] (hz : theta_parameter_condition_1 M τ z)
    (h0 : ∀ j, the_102 M τ (z j) (standard_derivation_conditions hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × Der_100 g M // p.1 ≠ j} base_field)
    (P : Fin n → MvPolynomial (Der_100 g M) base_field) (hP : LinearIndependent base_field fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => evaluation_coordinate hM τ (z p.1.1) p.1.2) (A i) *
      aeval (evaluation_coordinate hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => evaluation_coordinate hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := standard_derivation_conditions (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let h_loc_18859 : {p : J × Der_100 g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let h_loc_16640 : {b : J // b ≠ j} → {p : J × Der_100 g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let bilinear_indexed_matrix : Fin n → MvPolynomial (Der_100 g M) base_field := fun k => selected_monomial_transform hM D (P k)
  let h_loc_23273 : Fin n → MvPolynomial {p : J × Der_100 g M // p.1 ≠ j} base_field :=
    fun k => reindex_polynomial_by_degree h_loc_18859 h_loc_16640 (fun _ => D') (A k)
  have h_loc_19178 : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, fiber_exponent h_loc_18859 b m ≤ D' := fun k m hm b =>
    (support_weight_le_total_degree h_loc_18859 b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => polynomial_substitution_holds _ _ base_field ℂ h_loc_18859 h_loc_16640 (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have h_loc_7099 : ∀ k, aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (z p.1.1) p.1.2) (h_loc_23273 k) =
      (∏ b : {b : J // b ≠ j}, the_102 M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => evaluation_coordinate hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have h_mem_1051 : ∀ k (w : Fin g → ℂ), the_102 M τ w c0 ≠ 0 →
      aeval (fun c => the_102 M τ w c) (bilinear_indexed_matrix k) = the_102 M τ w c0 ^ D * aeval (evaluation_coordinate hM τ w) (P k) :=
    fun k w hw => (aeval_homogenized_polynomial_1 (K := ℂ) D (P k) (h_loc_19178 k)).1 _ hw
  have hPx : ∀ k, aeval x (bilinear_indexed_matrix k) = aeval x (P k) := fun k => by
    rw [(aeval_homogenized_polynomial_1 (K := E) D (P k) (h_loc_19178 k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have h_loc_23806 : ∀ k, (bilinear_indexed_matrix k).IsHomogeneous D := fun k => (aeval_homogenized_polynomial_1 (K := ℂ) D (P k) (h_loc_19178 k)).2
  let G : MvPolynomial (J × Der_100 g M) base_field :=
    ∑ k, rename Subtype.val (h_loc_23273 k) * rename (fun c => (j, c)) (bilinear_indexed_matrix k)
  have h_loc_2234 : ∀ w : J → Fin g → ℂ, aeval (period_derivative_value M τ w) G = ∑ k,
      aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (w p.1.1) p.1.2) (h_loc_23273 k) *
        aeval (fun c => the_102 M τ (w j) c) (bilinear_indexed_matrix k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (period_derivative_value M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [h_loc_2234]
    have : ∀ k, aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (z p.1.1) p.1.2) (h_loc_23273 k) *
        aeval (fun c => the_102 M τ (z j) c) (bilinear_indexed_matrix k) =
        ((∏ b : {b : J // b ≠ j}, the_102 M τ (z b.1) c0 ^ D') * the_102 M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => evaluation_coordinate hM τ (z p.1.1) p.1.2) (A k) *
            aeval (evaluation_coordinate hM τ (z j)) (P k)) := fun k => by
      rw [h_loc_7099 k, h_mem_1051 k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have h_loc_20120 : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (eve_101 τ (q (h_loc_18859 p))) p.1.2) (h_loc_23273 k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [embedded_coordinate_condition] at hq
    choose y κ h_arg_594 using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => eva_108 (eve_101 τ (q b)) (by rw [h_arg_594 b, hb, zero_smul])
    let α : Fin n → base_field := fun k => aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => y (h_loc_18859 p) p.1.2) (h_loc_23273 k)
    have eval_weighted_homogeneous_smul_1 : ∀ k, aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} =>
        the_102 M τ (eve_101 τ (q (h_loc_18859 p))) p.1.2) (h_loc_23273 k) = (∏ b, κ b ^ D') * algebraMap base_field ℂ (α k) := fun k => by
      have e : (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (eve_101 τ (q (h_loc_18859 p))) p.1.2) =
          fun p => κ (h_loc_18859 p) * (algebraMap base_field ℂ ∘ fun p => y (h_loc_18859 p) p.1.2) p := by
        funext p
        rw [h_arg_594]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap base_field ℂ ∘ fun p => y (h_loc_18859 p) p.1.2), aeval_algebraMap_apply]
    have h_loc_544 : ∀ wei_121 : Fin g → ℂ,
        ∑ k, algebraMap base_field ℂ (α k) * aeval (fun c => the_102 M τ wei_121 c) (bilinear_indexed_matrix k) = 0 := by
      intro wei_121
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then wei_121 else eve_101 τ (q ⟨b', h⟩)
      have := hG w
      rw [h_loc_2234] at this
      have weighted_idempotent_presentation : (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (w p.1.1) p.1.2) =
          fun p => the_102 M τ (eve_101 τ (q (h_loc_18859 p))) p.1.2 := funext fun p => by
        show the_102 M τ (w p.1.1) p.1.2 = the_102 M τ (eve_101 τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = eve_101 τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = wei_121 := by simp [w]
      simp only [weighted_idempotent_presentation, eval_weighted_homogeneous_smul_1, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (Der_100 g M) base_field := ∑ k, α k • bilinear_indexed_matrix k
    have h_loc_10945 : Q ∈ period_relation_ideal base_field (algebraMap base_field ℂ) τ M := (mem_period_ideal_iff Q).2 fun wei_121 => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact h_loc_544 wei_121
    have h_loc_16203 : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (h_loc_23806 k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D h_loc_16203).2 h_loc_10945
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [eval_weighted_homogeneous_smul_1 k, hα k, map_zero, mul_zero]
  have szp_100 : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (v (h_loc_18859 p)) p.1.2) (h_loc_23273 k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × Der_100 g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => the_102 M τ (v (h_loc_18859 p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (h_loc_18859 p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (v (h_loc_18859 p)) p.1.2) (h_loc_23273 k) :=
      (differentiable_aeval_1 (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => the_102 M τ (v (h_loc_18859 p)) p.1.2) hp (h_loc_23273 k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => eve_101 τ (q b) :=
      DenseRange.piMap fun _ => h_loc_17519
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => h_loc_20120 q k)) v
  have := (szp_100 i fun b => z b.1 :
    aeval (fun p : {p : J × Der_100 g M // p.1 ≠ j} => the_102 M τ (z p.1.1) p.1.2) (h_loc_23273 i) = 0)
  rw [h_loc_7099 i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem theta_differentiability_estimate (hx : period_coordinate_condition τ hM x) (hτ : NonvanishingHolomorphicLift τ)
    (eva_108 : ∀ w, the_102 M τ w ≠ 0) (h_loc_17519 : DenseRange (eve_101 τ))
    (hd : ∀ c : Der_100 g M, Differentiable ℂ fun w => the_102 M τ w c)
    [Fintype J] [DecidableEq J] (hz : theta_parameter_condition_1 M τ z)
    (h0 : ∀ j, the_102 M τ (z j) (standard_derivation_conditions hM) ≠ 0) (ev : J → E →ₐ[base_field] ℂ)
    (exi_115 : ∀ j (P : MvPolynomial (Der_100 g M) base_field), ev j (aeval x P) = aeval (evaluation_coordinate hM τ (z j)) P) :
    independent_embedding_ranges (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × Der_100 g M // p.1 ≠ j} base_field →ₐ[base_field] ℂ :=
    aeval fun p => evaluation_coordinate hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin base_field (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin base_field (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := exists_ratio_of_linear_combinations x hx.1 y
    rw [map_div₀, exi_115, exi_115]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × Der_100 g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × Der_100 g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := exists_fraction_of_mem_adjoin_range Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have h_exists : ∀ k, ∃ P Q : MvPolynomial (Der_100 g M) base_field,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := exists_ratio_of_linear_combinations x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ h_ne_zero_368 using h_exists
  set d : E := ∏ l, aeval x (Q l) with h_arg_11332
  set h_le_1636 : ℂ := ∏ l, Φ (B l) with h_arg_6351
  have has_matrix_derivative_at_ratio : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => h_ne_zero_368 l
  have h_ne_zero_303 : h_le_1636 ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (Der_100 g M) base_field := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × Der_100 g M // p.1 ≠ j} base_field :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, h_arg_11332]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [h_ne_zero_368 k]
  have hA' : ∀ k, Φ (A' k) = cf k * h_le_1636 := fun k => by
    simp only [A', map_mul, map_prod, hAB k, h_arg_6351]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have coefficient_linear_map_3 : LinearIndependent base_field fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right has_matrix_derivative_at_ratio
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (evaluation_coordinate hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (evaluation_coordinate hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← exi_115, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * h_le_1636 * (ev j (a k) * ev j d)
        = (h_le_1636 * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := theta_relation_of_dense_range hx hτ eva_108 h_loc_17519 hd hz h0 j A' P' coefficient_linear_map_3 hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right h_ne_zero_303)

end DifferentialCoordinateSystem

open DifferentialCoordinateSystem in
public theorem submodule_condition_holds : submodule_condition := by
  intro h_loc_6248 _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨eva_108, -, -, h_loc_17519, -, hdc⟩ := h_loc_6248 g M hM τ hEven hτ
  refine ⟨countable_of_finitely_generated x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [eventually_residual_theta_condition (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, the_102 M τ (z j) (standard_derivation_conditions hM) ≠ 0 := fun j => hz.theta_value_ne_zero_of_exists (hdc _).2 j
  choose ev exi_115 using fun j => evaluation_commutes_with_aeval hx hz h0 j
  exact ⟨ev, fun j => bounded_power_series_sum_of_eval_eq hx (h0 j) (exi_115 j),
    theta_differentiability_estimate hx hτ eva_108 h_loc_17519 (fun c => (hdc c).1) hz h0 ev exi_115⟩

end w_arith.AbelianHeights_1.Dual
