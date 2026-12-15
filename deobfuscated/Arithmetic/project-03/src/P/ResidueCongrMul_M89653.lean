module
public import P.ExistsReciprocalRelation_M84773

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open w_arith.V

namespace invariant_family_of_reciprocal_relation

section Point
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_of_cross_mul {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp only [FieldValuedPoint.val, h, ↓reduceDIte]

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_of_cross_mul z (zero_mem _)]
  exact map_zero z.φ

theorem val_100 : z.val 1 = 1 := by
  rw [val_of_cross_mul z (one_mem _)]
  exact map_one z.φ

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_of_cross_mul z (add_mem hx hy), val_of_cross_mul z hx, val_of_cross_mul z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_of_cross_mul z (mul_mem hx hy), val_of_cross_mul z hx, val_of_cross_mul z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem valuation_bound_of_curve_expansion {x : K} (hx : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  rw [val_of_cross_mul z (pow_mem hx n), val_of_cross_mul z hx]
  exact map_pow z.φ ⟨x, hx⟩ n

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using place_val_zero z
  | cons a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons, has_value_at_add z (h a (Finset.mem_cons_self a s)) (sum_mem hs), ih hs]

theorem has_value_at_prod {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using val_100 z
  | cons a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, Finset.prod_cons, residue_congr_mul z (h a (Finset.mem_cons_self a s)) (prod_mem hs), ih hs]

theorem map_inv_of_mem {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← residue_congr_mul z hy hy', mul_inv_cancel₀ h0, val_100])

theorem place_aeval {k ι : Type} [Field k] [Algebra k K] [Fintype ι] (P : MvPolynomial ι k) (x : ι → K)
    (hx : ∀ i, x i ∈ z.A) (hc : ∀ d ∈ P.support, algebraMap k K (P.coeff d) ∈ z.A) :
    z.val (MvPolynomial.aeval x P) =
      ∑ d ∈ P.support, z.val (algebraMap k K (P.coeff d)) * ∏ i, z.val (x i) ^ d i := by
  have hp : ∀ d : ι →₀ ℕ, ∏ i, x i ^ d i ∈ z.A := fun d => prod_mem fun i _ => pow_mem (hx i) _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', place_val_linear_combination z _ _ fun d hd => mul_mem (hc d hd) (hp d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [residue_congr_mul z (hc d hd) (hp d), has_value_at_prod z _ _ fun i _ => pow_mem (hx i) _]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => valuation_bound_of_curve_expansion z (hx i) _)

end Point

theorem monomial_prod_le {ι : Type} [Fintype ι] (x : ι → ℝ) (d : ι →₀ ℕ) (hd : d ≠ 0) {r : ℝ} (hr : r ≤ 1)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ r) : ∏ i, x i ^ d i ≤ r := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by simpa using Finsupp.ne_iff.1 hd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h_mem_588 : ∏ i ∈ Finset.univ.erase j, x i ^ d i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (h0 i) _) fun i _ => pow_le_one₀ (h0 i) ((h1 i).trans hr)
  have hxj : x j ^ d j ≤ x j := pow_le_of_le_one (h0 j) ((h1 j).trans hr) hj
  calc x j ^ d j * ∏ i ∈ Finset.univ.erase j, x i ^ d i ≤ x j * 1 :=
        mul_le_mul hxj h_mem_588 (Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _) (h0 j)
    _ ≤ r := by rw [mul_one]; exact h1 j

theorem monomial_prod_lt_one {Γ₀ ι : Type} [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] (x : ι → Γ₀)
    (d : ι →₀ ℕ) (hd : d ≠ 0) (h : ∀ i, x i < 1) : ∏ i, x i ^ d i < 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by simpa using Finsupp.ne_iff.1 hd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h_mem_588 : ∏ i ∈ Finset.univ.erase j, x i ^ d i ≤ 1 :=
    Finset.prod_le_one fun i _ => pow_le_one' (h i).le _
  have hxj : x j ^ d j < 1 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hn, pow_succ]
    exact (mul_le_of_le_one_left' (pow_le_one' (h j).le n)).trans_lt (h j)
  exact (mul_le_of_le_one_right' h_mem_588).trans_lt hxj

section FixedPairDecomposition
variable {k K : Type} [Field k] [Field K] [Algebra k K]

open Classical in
def differential_generators {A : Type} [Fintype A] (D : Derivation k K K) (s : A → K) (u : K) : Finset K :=
  (({u, u⁻¹} ∪ Finset.univ.image fun a => s a / D u) ∪
    Finset.univ.image fun p : A × A => (s p.1 * D (s p.2) - s p.2 * D (s p.1)) / D u ^ 3).filter (· ≠ 0)

variable {A : Type} [Fintype A] {D : Derivation k K K} {s : A → K} {u y : K}

theorem exists_nonzero_normalized_derivative : y ∈ differential_generators D s u ↔ (y = u ∨ y = u⁻¹ ∨ (∃ a, s a / D u = y) ∨
    ∃ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 = y) ∧ y ≠ 0 := by
  unfold differential_generators
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists, or_assoc]

theorem ne_zero_of_mem_uicc (hy : y ∈ differential_generators D s u) : y ≠ 0 := (exists_nonzero_normalized_derivative.1 hy).2

theorem forall_mem_derivative_family {p : K → Prop} (h₁ : p u) (h₂ : p u⁻¹) (h₃ : ∀ a, p (s a / D u))
    (h₄ : ∀ a b, p ((s a * D (s b) - s b * D (s a)) / D u ^ 3)) : ∀ y ∈ differential_generators D s u, p y := by
  intro y hy
  rcases (exists_nonzero_normalized_derivative.1 hy).1 with rfl | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [h₁, h₂, h₃ a, h₄ a b]

theorem mem_differential_generators (hy : y = u ∨ y = u⁻¹ ∨ (∃ a, s a / D u = y) ∨
    ∃ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 = y) (h0 : y ≠ 0) : y ∈ differential_generators D s u :=
  exists_nonzero_normalized_derivative.2 ⟨hy, h0⟩

end FixedPairDecomposition

end invariant_family_of_reciprocal_relation

open invariant_family_of_reciprocal_relation in
theorem valuation_extension_10 : invariant_family_of_reciprocal_relation := by
  classical
  intro hL int_109 k K _ _ _ _ hK D t h_loc_9617 A _ s hs
  let Y : {u : K // u ≠ 0 ∧ D u ≠ 0} → Finset K := fun u => differential_generators D s u.1
  obtain ⟨Ξ, h_loc_23822⟩ := int_109 k K _ Y (fun u y hy => ne_zero_of_mem_uicc hy) fun V hV => by
    obtain ⟨u, huV, h_arg_7220, h_loc_14607, h₁, h₂⟩ := hL k K hK D t h_loc_9617 A s hs V hV
    have hu : u ≠ 0 := by rintro rfl; exact h_loc_14607 (map_zero D)
    exact ⟨⟨u, hu, h_loc_14607⟩, forall_mem_derivative_family huV h_arg_7220 h₁ h₂⟩
  have hP : ∀ ψ : ∀ u : Ξ, {y // y ∈ Y u.1}, ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧
      MvPolynomial.aeval (fun u : Ξ => ((ψ u : K))⁻¹) P = 1 := fun ψ => h_loc_23822 (fun u => ψ u) fun u => (ψ u).2
  choose P hP₀ hP₁ using hP
  let M : ℕ := Finset.univ.sup fun ψ => (P ψ).support.card
  let S : Finset k := Finset.univ.biUnion fun ψ => (P ψ).support.image (P ψ).coeff
  let Γ : Finset K := (Ξ.biUnion fun u => Y u ∪ (Y u).image (·⁻¹) ∪ {D u.1 / u.1}) ∪ S.image (algebraMap k K)
  refine ⟨Ξ.image Subtype.val, Γ, S, (M + 1) ^ 2 + 2, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    exact v.2.2
  intro F _ z hΓ
  have hY : ∀ u ∈ Ξ, ∀ y ∈ Y u, y ∈ z.A := fun u hu y hy => hΓ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ (Finset.mem_union_left _ hy)⟩))
  have h_loc_18723 : ∀ u ∈ Ξ, ∀ y ∈ Y u, y⁻¹ ∈ z.A := fun u hu y hy => hΓ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))⟩))
  have h_loc_14607 : ∀ u ∈ Ξ, D u.1 / u.1 ∈ z.A := fun u hu => hΓ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩))
  have h_loc_16179 : ∀ ψ, ∀ d ∈ (P ψ).support, (P ψ).coeff d ∈ S := fun ψ d hd =>
    Finset.mem_biUnion.2 ⟨ψ, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
  have hS : ∀ ψ, ∀ d ∈ (P ψ).support, algebraMap k K ((P ψ).coeff d) ∈ z.A := fun ψ d hd =>
    hΓ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h_loc_16179 ψ d hd)))
  have has_matrix_derivative_at_ratio : ∀ ψ, ∀ d ∈ (P ψ).support, d ≠ 0 := by
    rintro ψ d hd rfl
    exact MvPolynomial.mem_support_iff.1 hd (by rw [← MvPolynomial.constantCoeff_eq]; exact hP₀ ψ)
  have local_valuation_transfer_of_variable_family : ∀ ψ : ∀ u : Ξ, {y // y ∈ Y u.1}, 1 = ∑ d ∈ (P ψ).support,
      z.val (algebraMap k K ((P ψ).coeff d)) * ∏ u, (z.val (ψ u))⁻¹ ^ d u := by
    intro ψ
    have hx : ∀ u : Ξ, ((ψ u : K))⁻¹ ∈ z.A := fun u => h_loc_18723 u.1 u.2 _ (ψ u).2
    rw [← val_100 z, ← hP₁ ψ, place_aeval z _ _ hx (hS ψ)]
    refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [map_inv_of_mem z (hY u.1 u.2 _ (ψ u).2) (hx u) (ne_zero_of_mem_uicc (ψ u).2)]
  refine ⟨fun w ν hν h_loc_19967 => ?_, fun O h_mem_2040 => ?_⟩
  ·
    set T : ℝ := (M + 1) * ν with hT
    have pol_110 : 1 ≤ T := by
      rw [hT]; nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    obtain ⟨u, hu, noe_100⟩ : ∃ u ∈ Ξ, ∀ y ∈ Y u, w (z.val y) ≤ T := by
      by_contra eva_108
      simp only [not_exists, not_and, not_forall, not_le] at eva_108
      have hch : ∀ u : Ξ, ∃ y ∈ Y u.1, T < w (z.val y) := fun u => by
        obtain ⟨y, hy, h⟩ := eva_108 u.1 u.2
        exact ⟨y, hy, h⟩
      choose f hf h_loc_21738 using hch
      let ψ : ∀ u : Ξ, {y // y ∈ Y u.1} := fun u => ⟨f u, hf u⟩
      have h_loc_5629 : ∀ d ∈ (P ψ).support,
          w (z.val (algebraMap k K ((P ψ).coeff d)) * ∏ u, (z.val (ψ u))⁻¹ ^ d u) ≤ ν * T⁻¹ := by
        intro d hd
        rw [map_mul, map_prod]
        refine mul_le_mul (h_loc_19967 _ (h_loc_16179 ψ d hd)) ?_ (Finset.prod_nonneg fun u _ => w.nonneg _) (by linarith)
        simp_rw [map_pow, map_inv₀]
        refine monomial_prod_le _ d (has_matrix_derivative_at_ratio ψ d hd) (inv_le_one_of_one_le₀ pol_110) (fun u => inv_nonneg.2 (w.nonneg _))
          fun u => inv_anti₀ (by linarith) (h_loc_21738 u).le
      have hcard := Finset.le_sup (f := fun ψ => (P ψ).support.card) (Finset.mem_univ ψ)
      have h1 : (1 : ℝ) ≤ (P ψ).support.card * (ν * T⁻¹) := by
        calc (1 : ℝ) = w 1 := (map_one w).symm
          _ = w (∑ d ∈ (P ψ).support, _) := by rw [← local_valuation_transfer_of_variable_family ψ]
          _ ≤ ∑ d ∈ (P ψ).support, w _ := w.sum_le _ _
          _ ≤ ∑ d ∈ (P ψ).support, ν * T⁻¹ := Finset.sum_le_sum h_loc_5629
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have h_loc_6336 : ν * T⁻¹ = ((M : ℝ) + 1)⁻¹ := by
        rw [hT]; field_simp
      rw [h_loc_6336] at h1
      have hM : ((P ψ).support.card : ℝ) ≤ M := by exact_mod_cast hcard
      have : ((P ψ).support.card : ℝ) * ((M : ℝ) + 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
      linarith
    refine ⟨u.1, Finset.mem_image_of_mem _ hu, fun a => ?_⟩
    have hu0 : u.1 ≠ 0 := u.2.1
    have h_ne_zero_393 : D u.1 ≠ 0 := u.2.2
    have hN : T ^ 2 ≤ ((((M + 1) ^ 2 + 2 : ℕ) : ℝ)) * ν ^ ((M + 1) ^ 2 + 2) := by
      rw [hT, mul_pow]
      have h1 : ((M : ℝ) + 1) ^ 2 ≤ (((M + 1) ^ 2 + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : ν ^ 2 ≤ ν ^ ((M + 1) ^ 2 + 2) := pow_le_pow_right₀ hν (by omega)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    by_cases ha : s a = 0
    · rw [ha, place_val_zero, map_zero]
      exact mul_nonneg (by positivity) (w.nonneg _)
    have complex_function_pairing : s a / D u.1 ∈ Y u := mem_differential_generators (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))) (div_ne_zero ha h_ne_zero_393)
    have h_le_2871 : u.1 ∈ Y u := mem_differential_generators (Or.inl rfl) hu0
    have heq : s a = s a / D u.1 * (D u.1 / u.1) * u.1 := by field_simp
    rw [heq, residue_congr_mul z (mul_mem (hY u hu _ complex_function_pairing) (h_loc_14607 u hu)) (hY u hu _ h_le_2871),
      residue_congr_mul z (hY u hu _ complex_function_pairing) (h_loc_14607 u hu), map_mul, map_mul]
    have hA := noe_100 _ complex_function_pairing
    have hC := noe_100 _ h_le_2871
    calc w (z.val (s a / D u.1)) * w (z.val (D u.1 / u.1)) * w (z.val u.1)
        ≤ T * w (z.val (D u.1 / u.1)) * T :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA (w.nonneg _)) hC (w.nonneg _)
            (mul_nonneg (by linarith) (w.nonneg _))
      _ = T ^ 2 * w (z.val (D u.1 / u.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (w.nonneg _)
  ·
    obtain ⟨u, hu, noe_100⟩ : ∃ u ∈ Ξ, ∀ y ∈ Y u, z.val y ∈ O := by
      by_contra eva_108
      simp only [not_exists, not_and, not_forall] at eva_108
      have hch : ∀ u : Ξ, ∃ y ∈ Y u.1, z.val y ∉ O := fun u => by
        obtain ⟨y, hy, h⟩ := eva_108 u.1 u.2
        exact ⟨y, hy, h⟩
      choose f hf h_mem_1140 using hch
      let ψ : ∀ u : Ξ, {y // y ∈ Y u.1} := fun u => ⟨f u, hf u⟩
      have h_loc_18716 : ∀ u : Ξ, O.valuation (z.val (ψ u))⁻¹ < 1 := by
        intro u
        have hle : O.valuation (z.val (ψ u))⁻¹ ≤ 1 :=
          (O.valuation_le_one_iff _).2 ((O.mem_or_inv_mem _).resolve_left (h_mem_1140 u))
        refine lt_of_le_of_ne hle fun h1 => h_mem_1140 u ((O.valuation_le_one_iff _).1 ?_)
        rw [map_inv₀, inv_eq_one] at h1
        exact h1.le
      have hlt : O.valuation (1 : F) < 1 := by
        rw [local_valuation_transfer_of_variable_family ψ]
        refine Valuation.map_sum_lt _ one_ne_zero fun d hd => ?_
        rw [map_mul, map_prod]
        simp_rw [map_pow]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h_mem_2040 _ (h_loc_16179 ψ d hd)))).trans_lt
          (monomial_prod_lt_one _ d (has_matrix_derivative_at_ratio ψ d hd) h_loc_18716)
      exact (map_one O.valuation ▸ hlt).false
    have hu0 : u.1 ≠ 0 := u.2.1
    have h_ne_zero_393 : D u.1 ≠ 0 := u.2.2
    refine ⟨u.1, Finset.mem_image_of_mem _ hu, ?_, fun a => ?_, fun a b => ?_⟩
    · have h_le_2871 : u.1 ∈ Y u := mem_differential_generators (Or.inl rfl) hu0
      have h_mem_1443 : u.1⁻¹ ∈ Y u := mem_differential_generators (Or.inr (Or.inl rfl)) (inv_ne_zero hu0)
      have h1 := (O.valuation_le_one_iff _).2 (noe_100 _ h_le_2871)
      have h2 := (O.valuation_le_one_iff _).2 (noe_100 _ h_mem_1443)
      have height_bound_prod : O.valuation (z.val u.1) * O.valuation (z.val u.1⁻¹) = 1 := by
        rw [← map_mul, ← residue_congr_mul z (hY u hu _ h_le_2871) (hY u hu _ h_mem_1443), mul_inv_cancel₀ hu0, val_100, map_one]
      refine le_antisymm h1 ?_
      calc (1 : _) = _ := height_bound_prod.symm
        _ ≤ O.valuation (z.val u.1) := mul_le_of_le_one_right' h2
    · by_cases h0 : s a / D u.1 = 0
      · rw [h0, place_val_zero]; exact O.zero_mem
      exact noe_100 _ (mem_differential_generators (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))) h0)
    · by_cases h0 : (s a * D (s b) - s b * D (s a)) / D u.1 ^ 3 = 0
      · rw [h0, place_val_zero]; exact O.zero_mem
      exact noe_100 _ (mem_differential_generators (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩))) h0)

end w_arith.tower_pairing_criterion
