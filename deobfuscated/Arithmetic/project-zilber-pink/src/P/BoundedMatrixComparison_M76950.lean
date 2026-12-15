import P.EventuallyBoundedFamilyRelationOfMemAd_M40728
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
open Matrix Complex SiegelGeometry Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem prod_div_zpow_of_sum_zero_1 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def padic_series_coeff {k : Equ_100} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : Equ_100} [NumberField k]
theorem padic_series_coeff_nonneg (x : k) : 0 ≤ padic_series_coeff x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem padic_coeff_eq_of_cast_eq (h0 : integral_differential_tensor_lattice) {k' : Equ_100} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : padic_series_coeff x = padic_series_coeff x' := by
  have a := projective_height_eq_log_height_div_finrank h0 k x 1 one_ne_zero
  have b := projective_height_eq_log_height_div_finrank h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg complex_vector_height c).trans b)
theorem height_eq_of_complex_coordinates_eq {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, padic_series_coeff (y i) := Finset.sum_div _ _ _
theorem coefficient_le_height {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : padic_series_coeff (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => padic_series_coeff_nonneg (y i)) (Finset.mem_univ i)).trans (height_eq_of_complex_coordinates_eq y).ge
theorem padic_coeff_zpow (x : k) (n : ℤ) : padic_series_coeff (x ^ n) = n.natAbs * padic_series_coeff x := by rw [padic_series_coeff, logHeight₁_zpow, mul_div_assoc, padic_series_coeff]
theorem padic_coeff_prod_pow_le {ι : Type} [Fintype ι] (x : ι → k) : padic_series_coeff (∏ i, x i) ≤ ∑ i, padic_series_coeff (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem padic_series_coeff_add_assoc (a b c d : k) : padic_series_coeff (a * b / (c * d)) ≤ padic_series_coeff a + padic_series_coeff b + (padic_series_coeff c + padic_series_coeff d) := by
  simp only [padic_series_coeff, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem coordinate_field_lift (h0 : integral_differential_tensor_lattice) {X : Type} [Fintype X] {T : WittCoordinateLift (g + r)} {c₀ : analytic_index_space r → FiniteRelationWitnesses g M} {e : X → analytic_index_space r → ℤ} {k' : Equ_100}
    [NumberField k'] {y : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → k'} (hy : ∀ i, (y i : ℂ) = definable_coordinate_bounds (is_admissible_matrix.co M T) i)
    (ne : ∀ o, is_admissible_matrix.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : is_admissible_complex_matrix g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = adjoin_image_eq_top_of_base_change c₀ e T j) :
    (∀ j, padic_series_coeff (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, is_admissible_matrix.co M T (o, c₀ o) = is_admissible_matrix.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ is_admissible_matrix.co M T (o', c₀ o') = is_admissible_matrix.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) * (4 * ht z)) := by
  have a1 : ∀ p, padic_series_coeff (z (.inl p)) = padic_series_coeff (y (p, p.1, c₀ p.1)) := fun p => padic_coeff_eq_of_cast_eq h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, padic_series_coeff (z (.inr χ)) = padic_series_coeff (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => padic_coeff_eq_of_cast_eq h0 (by
    rw [hz]
    change ∏ o, is_admissible_matrix.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← prod_div_zpow_of_sum_zero_1 (fun o => is_admissible_matrix.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have frame_residual : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => padic_series_coeff_nonneg (y i)).trans (height_eq_of_complex_coordinates_eq y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (coefficient_le_height y _)).trans
        (le_mul_of_one_le_left frame_residual (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((padic_coeff_prod_pow_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) frame_residual)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (padic_coeff_zpow _ _).le.trans (mul_le_mul_of_nonneg_left (coefficient_le_height y _) (Nat.cast_nonneg _))
  have one : ∀ o, is_admissible_matrix.co M T (o, c₀ o) = is_admissible_matrix.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change is_admissible_matrix.co M T (o, c₀ o) / is_admissible_matrix.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, padic_series_coeff (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, padic_series_coeff, logHeight₁_one, zero_div]
      exact (padic_series_coeff_nonneg _).trans (coefficient_le_height z (.inl (o, c₀ o)))
    · refine le_trans ?_ (coefficient_le_height z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), padic_coeff_zpow]
      · exact le_mul_of_one_le_left (padic_series_coeff_nonneg _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [height_eq_of_complex_coordinates_eq, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, definable_coordinate_bounds, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (padic_series_coeff_add_assoc _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, coefficient_le_height z (.inl p), coefficient_le_height z (.inl q)]
end

theorem weighted_power_field_descent {𝔲 : Sub r} {T : WittCoordinateLift (g + r)} {k : Equ_100} (h : ∀ e : is_admissible_complex_matrix g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (map_mod_principal S) = 0) → ∏ j, is_admissible_matrix.co M T j ^ e j ∈ k) {X : Type} (c₀ : analytic_index_space r → FiniteRelationWitnesses g M)
    {e : X → analytic_index_space r → ℤ} (he : ∀ χ, subset_polynomial 𝔲 (e χ)) (j) : adjoin_image_eq_top_of_base_change c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change is_admissible_matrix.co M T p / is_admissible_matrix.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : is_admissible_matrix.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, adjoin_image_eq_top_of_base_change] using this

theorem tendsto_div_zero_of_mul_lt_denominator {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure BoundedMatrixComparison {𝔲 : Sub r} (D : dist_le_of_observable_family_close g r M 𝔲) (E : Equ_100) (V : Set (WittCoordinateLift (g + r)))
    (θ : Finset (InvolutionPreservingRepresentation r) × (analytic_index_space r → FiniteRelationWitnesses g M) × Set (is_admissible_complex_matrix g r M)) where
  T : WittCoordinateLift (g + r)
  (k k₁ : Equ_100)
  exists_extension_matrix_data : NumberField k
  number_field : NumberField k₁
  y : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : dou_100 M ∈ k
  rat : ∀ i, definable_coordinate_bounds (D.θ T) i ∈ k
  homogeneous_system_of_integral_extension : TorusCoordinateRealization M T k₁ y
  analytic_at_orbit_coordinates : witt_lift_set_point_condition 𝔲 V T
  wt : DifferentialHeightData k (Gal_100 M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => map_mod_principal S.1 m.1
  ne : ∀ o, is_admissible_matrix.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, is_admissible_matrix.co M T (some μ, θ.2.1 (some μ)) = is_admissible_matrix.co M T (none, θ.2.1 none)
  homogeneous_pullback_vanishing : ∀ j, is_admissible_matrix.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] BoundedMatrixComparison.exists_extension_matrix_data BoundedMatrixComparison.number_field
theorem height_constant_parameter_rank_nonneg (k : Equ_100) [NumberField k] {P t} (h : DifferentialHeightData k P t) : 0 ≤ field_height_constant k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end is_admissible_matrix.galois_equivariant_correspondence_growth.has_bounded_valuation_representation
