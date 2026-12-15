import P.CoreHypotheses_M83913
import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M61021
import P.CoeffMemRing_M42369
import P.HypersurfaceOfFiniteTrdeg_M92878

noncomputable section

open scoped LaurentSeries


namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.IntegralPolynomialValues

open OppositeUnipotentFactorization PolynomialHomogenization_1 prime_ideal_bound_1

variable {L : Type} [Field L] {g : ℕ}

def pair_component (C : FixedPairDecomposition L g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

theorem pair_component_sum_formula (C : FixedPairDecomposition L g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    (⟨pair_decomposition_series C t, pair_series_mem t⟩ : C.ring) = pair_component C (4 * g + 1) + ∑ j, ((t j : ℕ) : L) • pair_component C j := by
  apply Subtype.ext
  simp only [pair_decomposition_series, pair_component, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus_1.laurent_series_smul_eq_mul]
  exact (Algebra.smul_def _ _).symm

theorem pair_component_expansion (C : FixedPairDecomposition L g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    (⟨homogeneous_polynomial_window_estimate C u, polynomial_window_mem_ring u⟩ : C.ring) = pair_component C (4 * g) + ∑ j, ((u j : ℕ) : L) • pair_component C j := by
  apply Subtype.ext
  simp only [homogeneous_polynomial_window_estimate, pair_component, Subalgebra.coe_add]
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Genus_1.laurent_series_smul_eq_mul]
  exact (Algebra.smul_def _ _).symm

theorem sub_character_mem_span {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing) (χ : C.ring →ₐ[L] L) (x : C.ring) :
    x - algebraMap L C.ring (χ x) ∈ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      pair_component C j - algebraMap L C.ring (χ (pair_component C j))) := by
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin L (C.f '' Set.Iic (4 * g + 1)) := FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC ▸ hx
  induction hx' using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, hj, rfl⟩ := h
    refine Ideal.subset_span ⟨⟨j, by simp at hj; omega⟩, rfl⟩
  | algebraMap r =>
    have : (⟨algebraMap L L⸨X⸩ r, hx⟩ : C.ring) = algebraMap L C.ring r := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact Ideal.zero_mem _
  | add x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC ▸ hx1
    have hyr : y ∈ C.ring := FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC ▸ hy1
    have e : (⟨x + y, hx⟩ : C.ring) = ⟨x, hxr⟩ + ⟨y, hyr⟩ := rfl
    rw [e, map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (ihx hxr) (ihy hyr)
  | mul x y hx1 hy1 ihx ihy =>
    have hxr : x ∈ C.ring := FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC ▸ hx1
    have hyr : y ∈ C.ring := FinsuppSpan_2.ring_eq_adjoin_initial_gap_basis hC ▸ hy1
    have e : (⟨x * y, hx⟩ : C.ring) = ⟨x, hxr⟩ * ⟨y, hyr⟩ := rfl
    have key : (⟨x, hxr⟩ : C.ring) * ⟨y, hyr⟩ - algebraMap L C.ring (χ (⟨x, hxr⟩ * ⟨y, hyr⟩)) =
        (⟨x, hxr⟩ - algebraMap L C.ring (χ ⟨x, hxr⟩)) * ⟨y, hyr⟩ +
          algebraMap L C.ring (χ ⟨x, hxr⟩) * (⟨y, hyr⟩ - algebraMap L C.ring (χ ⟨y, hyr⟩)) := by
      rw [map_mul, map_mul]; ring
    rw [e, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (ihx hxr)) (Ideal.mul_mem_left _ _ (ihy hyr))

theorem hom_ext_pair_components {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing) {χ χ' : C.ring →ₐ[L] L}
    (h : ∀ j ≤ 4 * g + 1, χ' (pair_component C j) = χ (pair_component C j)) : χ' = χ := by
  ext x
  have hx := sub_character_mem_span hC χ x
  have exists_det_difference_representation : Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      pair_component C j - algebraMap L C.ring (χ (pair_component C j))) ≤ RingHom.ker χ' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker, h j (by omega)]
  have := exists_det_difference_representation hx
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem ker_le_span_centered_components {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing) (χ : C.ring →ₐ[L] L) :
    RingHom.ker χ ≤ Ideal.span (Set.range fun j : Fin (4 * g + 2) =>
      pair_component C j - algebraMap L C.ring (χ (pair_component C j))) := by
  intro x hx
  have := sub_character_mem_span hC χ x
  rwa [RingHom.mem_ker.1 hx, map_zero, sub_zero] at this

theorem exists_scalar_mod_ker_sq {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {x : A}
    (hx : x ∈ RingHom.ker χ) : ∃ c : L, x - algebraMap L A c * y₀ ∈ RingHom.ker χ ^ 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hx)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  refine ⟨χ r, ?_⟩
  have hr : r - algebraMap L A (χ r) ∈ RingHom.ker χ := by simp [RingHom.mem_ker]
  have e : r * y₀ + b - algebraMap L A (χ r) * y₀ = (r - algebraMap L A (χ r)) * y₀ + b := by ring
  rw [e]
  refine Ideal.add_mem _ ?_ hb
  rw [pow_two]
  exact Ideal.mul_mem_mul hr hy₀

theorem ker_le_span_add_square_of_congr {A : Type} [CommRing A] [Algebra L A] (χ : A →ₐ[L] L) {y₀ w : A}
    (hy₀ : y₀ ∈ RingHom.ker χ) (h : RingHom.ker χ ≤ Ideal.span {y₀} ⊔ RingHom.ker χ ^ 2) {k : L}
    (hk : k ≠ 0) (hw : w - algebraMap L A k * y₀ ∈ RingHom.ker χ ^ 2) :
    RingHom.ker χ ≤ Ideal.span {w} ⊔ RingHom.ker χ ^ 2 := by
  intro x hx
  obtain ⟨c, hc⟩ := exists_scalar_mod_ker_sq χ hy₀ h hx
  refine Submodule.mem_sup.2 ⟨algebraMap L A (c / k) * w,
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self w), x - algebraMap L A (c / k) * w, ?_, by ring⟩
  have e : x - algebraMap L A (c / k) * w =
      (x - algebraMap L A c * y₀) - algebraMap L A (c / k) * (w - algebraMap L A k * y₀) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hk]
    ring
  rw [e]
  exact Ideal.sub_mem _ hc (Ideal.mul_mem_left _ _ hw)

theorem laurent_condition_sub_const {a : ℕ} (ha : 0 < a) {y : L⸨X⸩} (hy : laurent_series_condition a y) (r : L) :
    laurent_series_condition a (y - algebraMap L L⸨X⸩ r) := by
  rw [Genus_1.algebra_map_eq_single_zero_3]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.1]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, hy.2 n hn]

theorem laurent_ne_zero_and_order {a : ℕ} {y : L⸨X⸩} (hy : laurent_series_condition a y) :
    y ≠ 0 ∧ y.order = -(a : ℤ) := by
  have eva_108 : y ≠ 0 := fun h => by
    have h1 := hy.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  refine ⟨eva_108, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)) ?_⟩
  by_contra hlt
  push Not at hlt
  exact eva_108 (HahnSeries.coeff_order_eq_zero.1 (hy.2 _ hlt))

theorem finite_grid_interpolation [IsAlgClosed L] (hSR : is_search_approximation)
    (h_loc_21030 : geometrically_integrally_closed) {C : FixedPairDecomposition L g} (hC : C.theta_value_entry_nonvanishing) (hg : 0 < g) {N : ℕ}
    (hN : ∀ i j : Fin (N + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j) (h_loc_11898 : 4 * g + 1 ≤ N)
    (F : (Fin (4 * g + 1) → Fin (N + 1)) → (Fin (4 * g) → Fin (N + 1)) → MvPolynomial (Fin 2) L)
    (hF : ∀ t u, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series C t) (homogeneous_polynomial_window_estimate C u) (F t u)) :
    IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ t u,
      MvPolynomial.eval ![χ ⟨pair_decomposition_series C t, pair_series_mem t⟩, χ ⟨homogeneous_polynomial_window_estimate C u, polynomial_window_mem_ring u⟩]
        (MvPolynomial.pderiv 1 (F t u)) ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := (h_loc_21030 g).1 L C hC
  have hcop : (4 * g + 1).Coprime (4 * g) := by simp
  have hSR' := fun t u => hSR L g (4 * g + 1) (4 * g) C ⟨pair_decomposition_series C t, pair_series_mem t⟩ ⟨homogeneous_polynomial_window_estimate C u, polynomial_window_mem_ring u⟩
    (F t u) hC (by omega) (by omega) hcop (pair_series_satisfies_laurent_condition hC t) (homogeneous_window_laurent_condition hC u) (hF t u)
  constructor
  swap
  · intro h
    refine h1.2 fun χ => ?_
    obtain ⟨t, u, htu⟩ := h χ
    obtain ⟨-, hk⟩ := ((hSR' t u).2 χ).1 htu
    exact ⟨_, by simp [RingHom.mem_ker], hk⟩
  intro h_le_1228 χ
  obtain ⟨y₀, hy₀, exists_det_difference_representation⟩ := h1.1 h_le_1228 χ
  set e : ℕ → C.ring := fun j => pair_component C j - algebraMap L C.ring (χ (pair_component C j)) with h_arg_13085
  have he : ∀ j, e j ∈ RingHom.ker χ := fun j => by simp [e, RingHom.mem_ker]
  choose c hc using fun j => exists_scalar_mod_ker_sq χ hy₀ exists_det_difference_representation (he j)
  have hc0 : ∃ j ≤ 4 * g + 1, c j ≠ 0 := by
    by_contra! szp_100
    apply h2 χ
    refine (ker_le_span_centered_components hC χ).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := hc j
    rw [szp_100 j (by omega), map_zero, zero_mul, sub_zero] at this
    exact this
  obtain ⟨t, ht⟩ := exists_grid_point_avoiding_hyperplanes (ι := Unit) hN {()} (by rw [Finset.card_singleton]; omega) (fun _ => c (4 * g + 1))
    (fun _ j => c j) (by
      intro _ _
      by_cases h : c (4 * g + 1) = 0
      · right
        obtain ⟨j, hj, hcj⟩ := hc0
        have hj' : j < 4 * g + 1 := lt_of_le_of_ne hj (by rintro rfl; exact hcj h)
        intro wed_100
        exact hcj (congrFun wed_100 ⟨j, hj'⟩)
      · exact Or.inl h)
  have hk := ht () (Finset.mem_singleton_self _)
  set k := c (4 * g + 1) + ∑ j : Fin (4 * g + 1), c j * ((t j : ℕ) : L) with h_arg_13750
  set y : C.ring := ⟨pair_decomposition_series C t, pair_series_mem t⟩ with h_arg_14383
  set w := y - algebraMap L C.ring (χ y) with h_arg_482
  have com_102 : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ' (pair_component C (4 * g + 1)) +
      ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (pair_component C j) := by
    intro χ'
    rw [h_arg_14383, pair_component_sum_formula, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hwe : w - algebraMap L C.ring k * y₀ = (e (4 * g + 1) - algebraMap L C.ring (c (4 * g + 1)) * y₀) +
      ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) := by
    have hsum : ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * (e j - algebraMap L C.ring (c j) * y₀) =
        ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j -
          (∑ j : Fin (4 * g + 1), algebraMap L C.ring (c j * ((t j : ℕ) : L))) * y₀ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
    have hwy : w = e (4 * g + 1) + ∑ j : Fin (4 * g + 1), algebraMap L C.ring ((t j : ℕ) : L) * e j := by
      rw [h_arg_482, com_102 χ, h_arg_14383, pair_component_sum_formula]
      simp only [e, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsum, hwy, h_arg_13750, map_add, map_sum]
    ring
  have hw : w - algebraMap L C.ring k * y₀ ∈ RingHom.ker χ ^ 2 := by
    rw [hwe]
    exact Ideal.add_mem _ (hc _) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hc j))
  have h_loc_6045 := ker_le_span_add_square_of_congr χ hy₀ exists_det_difference_representation hk hw
  obtain ⟨hw1, exists_norm_reduction⟩ := laurent_ne_zero_and_order
    (laurent_condition_sub_const (by omega) (pair_series_satisfies_laurent_condition hC t) (χ y))
  have h_loc_7145 : w ≠ 0 := fun h => hw1 (congrArg Subtype.val h)
  have hQ := h3 (4 * g + 1) w h_loc_7145 exists_norm_reduction
  have h_finite_9 : {χ' : C.ring →ₐ[L] L | χ' w = 0}.Finite := Set.finite_of_encard_le_coe hQ
  set s := h_finite_9.toFinset.erase χ with h_arg_4937
  have hs : s.card ≤ N := by
    have h4 : h_finite_9.toFinset.card ≤ 4 * g + 1 := by
      rw [h_finite_9.encard_eq_coe_toFinset_card] at hQ
      exact_mod_cast hQ
    calc s.card ≤ h_finite_9.toFinset.card := Finset.card_erase_le
      _ ≤ N := by omega
  have h_loc_14230 : ∀ χ' : C.ring →ₐ[L] L, χ' w = χ' y - χ y := by
    intro χ'
    rw [h_arg_482, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  have h_loc_8020 : ∀ (u : Fin (4 * g) → Fin (N + 1)) (χ' : C.ring →ₐ[L] L),
      χ' ⟨homogeneous_polynomial_window_estimate C u, polynomial_window_mem_ring u⟩ = χ' (pair_component C (4 * g)) +
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (pair_component C j) := by
    intro u χ'
    rw [pair_component_expansion, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
  set d : (C.ring →ₐ[L] L) → ℕ → L := fun χ' j => χ' (pair_component C j) - χ (pair_component C j) with h_arg_11332
  obtain ⟨u, hu⟩ := exists_grid_point_avoiding_hyperplanes hN s hs (fun χ' => d χ' (4 * g)) (fun χ' j => d χ' j) (by
    intro χ' hχ'
    by_contra! house_zero_2
    obtain ⟨h4, wed_100⟩ := house_zero_2
    obtain ⟨eva_108, hmem⟩ := Finset.mem_erase.1 hχ'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_loc_14230, sub_eq_zero] at hmem
    apply eva_108
    have hei_109 : ∀ j ≤ 4 * g, χ' (pair_component C j) = χ (pair_component C j) := by
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · have := congrFun wed_100 ⟨j, hj⟩
        simpa [d, sub_eq_zero] using this
      · simpa [d, sub_eq_zero] using h4
    apply hom_ext_pair_components hC
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hei_109 j (by omega)
    · rw [com_102 χ', com_102 χ] at hmem
      have hsum : ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ' (pair_component C j) =
          ∑ j : Fin (4 * g + 1), ((t j : ℕ) : L) * χ (pair_component C j) :=
        Finset.sum_congr rfl fun j _ => by rw [hei_109 j (by omega)]
      rw [hsum] at hmem
      exact add_right_cancel hmem)
  have huniq : ∀ χ' : C.ring →ₐ[L] L, χ' y = χ y →
      χ' ⟨homogeneous_polynomial_window_estimate C u, polynomial_window_mem_ring u⟩ = χ ⟨homogeneous_polynomial_window_estimate C u, polynomial_window_mem_ring u⟩ → χ' = χ := by
    intro χ' hy' hz'
    by_contra eva_108
    have hmem : χ' ∈ s := Finset.mem_erase.2 ⟨eva_108, by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, h_loc_14230, hy', sub_self]⟩
    apply hu χ' hmem
    rw [h_loc_8020 u χ', h_loc_8020 u χ] at hz'
    have hsum : ∑ j : Fin (4 * g), (χ' (pair_component C j) - χ (pair_component C j)) * ((u j : ℕ) : L) =
        ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ' (pair_component C j) -
          ∑ j : Fin (4 * g), ((u j : ℕ) : L) * χ (pair_component C j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    show χ' (pair_component C (4 * g)) - χ (pair_component C (4 * g)) +
      ∑ j : Fin (4 * g), (χ' (pair_component C j) - χ (pair_component C j)) * ((u j : ℕ) : L) = 0
    rw [hsum]
    linear_combination hz'
  exact ⟨t, u, ((hSR' t u).2 χ).2 ⟨huniq, h_loc_6045⟩⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.IntegralPolynomialValues
