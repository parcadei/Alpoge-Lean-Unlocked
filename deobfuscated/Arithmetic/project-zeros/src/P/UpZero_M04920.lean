module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M11015

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
open Flat (half_support_integral)

variable {a b : FiniteVariableFamily}

theorem product_congr_on_variable_fibers {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : FiniteVariableFamily) (q : J → double_block_equiv)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : CommonPlacement 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset double_block_equiv := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let g : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨⟨P, Subtype.val, fun v => ⟨a.y v, by simp [P]⟩, fun v => ⟨b.y v, by simp [P]⟩,
    fun _ => rfl, fun _ => rfl, fun z x x' => ∏ j with g j = z, A j x x', ?_⟩,
    fun x x' => prod_fiberwise _ g _⟩
  intro z x₁ x₂ x₁' x₂' h h'
  refine prod_congr rfl fun j hj => loc j _ _ _ _ (fun v wed_100 => h v ?_) fun v wed_100 => h' v ?_ <;>
    exact (Subtype.ext wed_100).trans (mem_filter.1 hj).2

theorem finite_configuration_locality {J : Type} [Fintype J] (q : J → double_block_equiv)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card x') : a.SiegelGeneratorStep b := by
  obtain ⟨S, hS⟩ := product_congr_on_variable_fibers a b q A loc
  exact ⟨S, fun x => by simp_rw [hS]; exact hT x,
    fun x x' hb hz => hw x x' hb (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z)⟩

def Loc (a b : FiniteVariableFamily) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

open Classical in
private lemma prod_ite_eq' {V R : Type} [Fintype V] [CommMonoidWithZero R] {X : V → Type}
    (x y : ∀ v, X v) (f : V → R) :
    ∏ v, (if x v = y v then f v else 0) = if x = y then ∏ v, f v else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨v, wed_100⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ v) (ite_eq_right wed_100)

open Classical in
theorem transfer_of_fiberwise_map (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r)
    (hT : ∀ x, a.T x = b.T (r x)) (hw : ∀ x, a.T x ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card (r x)) : a.labelled_configuration_relation b := by
  refine .single (finite_configuration_locality b.y (fun v x x' => if r x v = x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [hr j _ _ h, h' j rfl]) (fun x => ?_) fun x x' hb h => ?_)
  · simp [prod_ite_eq', ite_mul, hT]
  · obtain rfl : r x = x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x (hT x ▸ hb)

open Classical in
theorem support_transport_bound (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂)
    (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (exists_theta_mem_mul_with_smul_identity : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x)
    (hw : ∀ x, b.T x ≠ 0 → a.norm_sum_le_homogeneous_card (m x) ≤ b.norm_sum_le_homogeneous_card x) : a.labelled_configuration_relation b := by
  refine .single (finite_configuration_locality a.y (fun v x x' => if x v = m x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [h j rfl, hm j _ _ h']) (fun x => ?_) fun x x' hb h => ?_)
  · simp only [prod_ite_eq', prod_const_one, ite_mul, one_mul, zero_mul]
    by_cases ha : a.T x = 0
    · refine ha.trans (sum_eq_zero fun x' _ => ?_).symm
      split_ifs with e
      · by_contra hb; exact hb (by rw [← hT x' hb, ← e, ha])
      · rfl
    obtain ⟨x', hb, rfl⟩ := exists_theta_mem_mul_with_smul_identity x ha
    rw [sum_eq_single x' (fun x'' _ eva_108 => ?_) (by simp), ite_eq_left rfl, hT x' hb]
    split_ifs with e
    · by_contra hb'; exact eva_108 (inj _ _ hb' hb e.symm)
    · rfl
  · obtain rfl : x = m x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x' hb

theorem labelled_relation_of_reindex (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (exists_theta_mem_mul_with_smul_identity : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.norm_sum_le_homogeneous_card x = b.norm_sum_le_homogeneous_card (r x)) : a.labelled_configuration_relation b ∧ b.labelled_configuration_relation a :=
  ⟨transfer_of_fiberwise_map r hr hT fun x h => (hw x h).le,
    support_transport_bound r hr (fun _ _ _ _ e => inj e) (fun x h => (hT x).symm)
      (fun x' h => (exists_theta_mem_mul_with_smul_identity x' h).imp fun x e => ⟨by rw [hT, e]; exact h, e⟩)
      fun x h => (hw x h).ge⟩

open Classical in
theorem polynomial_growth_weight_slice (a : FiniteVariableFamily) (g : ∀ v, a.X v → ℕ) (e : ℕ)
    (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.restrict_ultrascale fun x => if ∑ v, g v (x v) = e then a.T x else 0).PolynomialGrowthFiltration a := by
  obtain ⟨S, hS⟩ := product_congr_on_variable_fibers (a.restrict_ultrascale fun x => if ∑ v, g v (x v) = e then a.T x else 0) a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun j _ _ _ _ h h' => by rw [h j rfl, h' j rfl]
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x x' : ∀ v, a.X v) hb hz => ?_⟩
  · simp only [hS x, prod_ite_eq', FiniteVariableFamily.restrict_ultrascale, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases ha : a.T x = 0
    · simp [ha]
    have := h x ha
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · have := hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z
    simp only [prod_ite_eq'] at this
    obtain rfl : x' = x := by_contra fun e => this (ite_eq_right e)
    exact le_rfl

section partial_assignment_value
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem partial_assignment_value_single {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (hx : ∀ l, z ⟨i, l⟩ = some (x l)) : FiniteVariableFamily.partial_assignment_value i T z = T x := by
  classical
  rw [FiniteVariableFamily.partial_assignment_value, ite_eq_left h,
    sum_eq_single x (fun x' _ eva_108 => ite_eq_right fun h' => eva_108 ?_) (by simp), ite_eq_left hx]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l))

theorem support_of_nonzero_block_value (h : FiniteVariableFamily.partial_assignment_value i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [FiniteVariableFamily.partial_assignment_value] at h
  split_ifs at h with h0
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨h0, x, ite_ne_right_iff.1 hx⟩
  · exact absurd rfl h

end partial_assignment_value

section auxiliary_scale_bounds_1
variable {V : Type} [Fintype V]

theorem dist_le_half_support_integral (y : V → double_block_equiv) (u v : V) : dist (y u) (y v) ≤ half_support_integral y := by
  rw [half_support_integral_eq_range]
  exact dist_le_set_bound (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_vertical_eq_sub {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : double_block_equiv) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h)]

theorem up_zero : (!₂[0, 0] : double_block_equiv) = 0 := by
  simp

theorem dist_zero_vertical {t : ℝ} (h : 0 ≤ t) : dist (0 : double_block_equiv) !₂[0, t] = t := by
  rw [← up_zero, dist_vertical_eq_sub h, sub_zero]

theorem half_support_integral_le (y : V → double_block_equiv) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : half_support_integral y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded ({0, !₂[0, s]} : Set double_block_equiv) := (Set.toFinite _).isBounded
  have h0 : (0 : double_block_equiv) ∈ convexHull ℝ {0, !₂[0, s]} := subset_convexHull ℝ _ (by simp)
  have hK : witt_lift_binary_variable_weight (convexHull ℝ {0, !₂[0, s]}) = s := by
    rw [width_convex_hull hb, ← Matrix.range_cons_cons_empty (0 : double_block_equiv) !₂[0, s] ![], ← half_support_integral_eq_range,
      half_support_integral_pair, dist_zero_vertical hs]
  rw [half_support_integral_eq_range, ← hK]
  refine width_le_add_pi_mul (isBounded_convexHull.2 hb) hR ?_
  rintro _ ⟨v, rfl⟩
  rcases h v with hn | ⟨τ, ⟨h_loc_2638, h_mem_2368⟩, he⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  refine ⟨y v, ?_, by rwa [dist_self]⟩
  rcases hs.eq_or_lt with rfl | hpos
  · rw [he, le_antisymm h_mem_2368 h_loc_2638]; exact subset_convexHull ℝ _ (by simp)
  have : y v = (τ / s) • !₂[0, s] := by
    rw [he]; ext i; fin_cases i <;> simp [hpos.ne']
  rw [this]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 (subset_convexHull ℝ _ (by simp))
    ⟨div_nonneg h_loc_2638 hs, (div_le_one hpos).2 h_mem_2368⟩

end auxiliary_scale_bounds_1
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
