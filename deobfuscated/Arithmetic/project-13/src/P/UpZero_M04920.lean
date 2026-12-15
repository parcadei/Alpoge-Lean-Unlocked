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
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : CommonPlacement 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset double_block_equiv := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let q' : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨{ Z := P
            place := Subtype.val
            p := fun v => ⟨a.y v, by simp [P]⟩
            p' := fun v => ⟨b.y v, by simp [P]⟩
            hp := fun _ => rfl
            hp' := fun _ => rfl
            A := fun z x x' => ∏ j with q' j = z, A j x x'
            loc := fun z x₁ x₂ x₁' x₂' h h' => prod_congr rfl fun j hj => ?_ }, fun x x' => ?_⟩
  · have hj' : q' j = z := (mem_filter.1 hj).2
    exact loc j _ _ _ _ (fun v wed_100 => h v (hj' ▸ Subtype.ext wed_100)) fun v wed_100 => h' v (hj' ▸ Subtype.ext wed_100)
  · exact prod_fiberwise univ q' _

theorem finite_configuration_locality {J : Type} [Fintype J] (q : J → double_block_equiv) (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card x') : a.SiegelGeneratorStep b := by
  obtain ⟨S, hS⟩ := product_congr_on_variable_fibers a b q A loc
  refine ⟨S, fun x => by simp only [hS, hT x], fun x x' h h' => hw x x' h ?_⟩
  rw [← hS]
  exact prod_ne_zero_iff.2 fun z _ => h' z

def Loc (a b : FiniteVariableFamily) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

theorem transfer_of_fiberwise_map (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (hT : ∀ x, a.T x = b.T (r x))
    (hw : ∀ x, a.T x ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card (r x)) : a.labelled_configuration_relation b := by
  classical
  have key : ∀ x x', (∏ v, if x' v = r x v then (1 : ℚ) else 0) = if x' = r x then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (finite_configuration_locality b.y (fun v x x' => if x' v = r x v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hr v x₁ x₂ h, h' v rfl]
  · intro x
    simp [key, hT]
  · intro x x' h h'
    obtain rfl : x' = r x := by simpa [key] using h'
    exact hw x (hT x ▸ h)

theorem support_transport_bound (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂) (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (exists_theta_mem_mul_with_smul_identity : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x) (hw : ∀ x, b.T x ≠ 0 → a.norm_sum_le_homogeneous_card (m x) ≤ b.norm_sum_le_homogeneous_card x) :
    a.labelled_configuration_relation b := by
  classical
  have key : ∀ x x', (∏ v, if x v = m x' v then (1 : ℚ) else 0) = if x = m x' then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine FiniteVariableFamily.SiegelGeneratorStep.prime_degree_bounds_map_cast_int_matrix (finite_configuration_locality a.y (fun v x x' => if x v = m x' v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hm v x₁' x₂' h', h v rfl]
  · intro x
    simp only [key]
    by_cases hx : ∃ x', b.T x' ≠ 0 ∧ m x' = x
    · obtain ⟨x', hx', rfl⟩ := hx
      rw [sum_eq_single x', ite_eq_left rfl, one_mul, hT x' hx']
      · intro x'' _ eva_108
        by_cases h0 : b.T x'' = 0
        · rw [h0, mul_zero]
        · rw [ite_eq_right fun e => eva_108 (inj _ _ h0 hx' e.symm), zero_mul]
      · simp
    · rw [not_not.1 fun h => hx (exists_theta_mem_mul_with_smul_identity x h)]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_cases h0 : b.T x' = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_right fun e => hx ⟨x', h0, e.symm⟩, zero_mul]
  · intro x x' h h'
    obtain rfl : x = m x' := by simpa [key] using h'
    exact hw x' h

theorem labelled_relation_of_reindex (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (exists_theta_mem_mul_with_smul_identity : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.norm_sum_le_homogeneous_card x = b.norm_sum_le_homogeneous_card (r x)) : a.labelled_configuration_relation b ∧ b.labelled_configuration_relation a := by
  refine ⟨transfer_of_fiberwise_map r hr hT fun x h => (hw x h).le, support_transport_bound r hr (fun _ _ _ _ e => inj e)
    (fun x _ => (hT x).symm) (fun x' h => ?_) fun x h => (hw x h).ge⟩
  obtain ⟨x, rfl⟩ := exists_theta_mem_mul_with_smul_identity x' h
  exact ⟨x, hT x ▸ h, rfl⟩

theorem polynomial_growth_weight_slice (a : FiniteVariableFamily) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.restrict_ultrascale fun x => if ∑ v, g v (x v) = e then a.T x else 0).PolynomialGrowthFiltration a := by
  classical
  have key : ∀ x x' : ∀ v, a.X v, (∏ v, if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0) =
      if x' = x then Polynomial.X ^ ∑ v, g v (x v) else 0 := fun x x' => by
    rw [prod_ite_zero, prod_pow_eq_pow_sum]; simp [funext_iff]
  obtain ⟨S, hS⟩ := product_congr_on_variable_fibers a a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun v x₁ x₂ x₁' x₂' h h' => by rw [h v rfl, h' v rfl]
  simp only [key] at hS
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x : ∀ v, a.X v) x' _ h' => ?_⟩
  · change (∑ x', (∏ z, S.A z x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then (if ∑ v, g v (x v) = e then a.T x else 0) else 0
    simp only [hS, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | omega | simp
  · have h1 : ∏ z, S.A z x x' ≠ 0 := prod_ne_zero_iff.2 fun z (_ : z ∈ univ) => h' z
    rw [hS] at h1
    obtain rfl : x' = x := (ite_ne_right_iff.1 h1).1
    exact le_rfl

section partial_assignment_value
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem partial_assignment_value_single {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (hx : ∀ l, z ⟨i, l⟩ = some (x l)) :
    FiniteVariableFamily.partial_assignment_value i T z = T x := by
  classical
  rw [FiniteVariableFamily.partial_assignment_value, ite_eq_left h, sum_eq_single x, ite_eq_left hx]
  · intro x' _ eva_108
    exact ite_eq_right fun h' => eva_108 (funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l)))
  · simp

theorem support_of_nonzero_block_value (h : FiniteVariableFamily.partial_assignment_value i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [FiniteVariableFamily.partial_assignment_value] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨h1, x, ite_ne_right_iff.1 hx⟩

end partial_assignment_value

section auxiliary_scale_bounds_1
variable {V : Type} [Fintype V]

theorem dist_le_half_support_integral (y : V → double_block_equiv) (u v : V) : dist (y u) (y v) ≤ half_support_integral y := by
  rw [half_support_integral_eq_range]
  exact dist_le_set_bound (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_vertical_eq_sub {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : double_block_equiv) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]

theorem up_zero : (!₂[0, 0] : double_block_equiv) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem dist_zero_vertical {t : ℝ} (h : 0 ≤ t) : dist (0 : double_block_equiv) !₂[0, t] = t := by
  rw [← up_zero, dist_vertical_eq_sub h, sub_zero]

theorem half_support_integral_le (y : V → double_block_equiv) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : half_support_integral y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded (Set.range ![(0 : double_block_equiv), !₂[0, s]]) := (Set.finite_range _).isBounded
  have h1 : witt_lift_binary_variable_weight (convexHull ℝ (Set.range ![(0 : double_block_equiv), !₂[0, s]])) = s := by
    rw [width_convex_hull hb, ← half_support_integral_eq_range, half_support_integral_pair, dist_zero_vertical hs]
  have h0 : (0 : double_block_equiv) ∈ convexHull ℝ (Set.range ![(0 : double_block_equiv), !₂[0, s]]) := subset_convexHull _ _ ⟨0, rfl⟩
  have ht : (!₂[0, s] : double_block_equiv) ∈ convexHull ℝ (Set.range ![(0 : double_block_equiv), !₂[0, s]]) := subset_convexHull _ _ ⟨1, rfl⟩
  rw [half_support_integral_eq_range]
  refine (width_le_add_pi_mul (isBounded_convexHull.2 hb) hR ?_).trans_eq (by rw [h1])
  rintro _ ⟨v, rfl⟩
  rcases h v with wed_100 | ⟨τ, hτ, wed_100⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  · refine ⟨y v, ?_, by rwa [dist_self]⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [wed_100, le_antisymm hτ.2 hτ.1]
      exact ht
    · have := (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 ht (t := τ / s)
        ⟨div_nonneg hτ.1 hs, div_le_one_of_le₀ hτ.2 hs⟩
      convert this using 1
      rw [wed_100]
      ext i
      fin_cases i <;> simp [hs'.ne']

end auxiliary_scale_bounds_1
end Ari_102.FiniteConfigurations.FiniteMatrixFamilies_1
