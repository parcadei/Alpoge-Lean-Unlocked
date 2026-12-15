import P.ArithmeticFunctionFamily_M32806
import P.ValuationPowDegreeLeOfTotalDegreeLe_M81133
set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FormalSeriesSpan
open Module Submodule Set Pointwise MvPowerSeries Filter

section
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] {q : ℕ} (τ : F →ₐ[k] MvPowerSeries (Fin q) F)
  {s s' : MvPowerSeries (Fin q) K}
theorem mem_filtered_section_of_step {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : valuation_bound_of_derivation_stability τ u c ∈ FilteredRationalSection τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem const_mul_map_mem_section {U : Set K} {u : K} (h : u ∈ U) (c : F) : C u * MvPowerSeries.map (algebraMap F K) (τ c) ∈ FilteredRationalSection τ U := by
  have := mem_filtered_section_of_step τ (fun _ : Unit => u) (fun _ => c) fun _ => h
  rwa [valuation_bound_of_derivation_stability, Fintype.sum_unique] at this
theorem constant_mem_filtered_section {U : Set K} {u : K} (h : u ∈ U) : C u ∈ FilteredRationalSection τ U := by
  have := const_mul_map_mem_section τ h 1
  rwa [map_one, map_one, mul_one] at this
variable {τ}
theorem filtered_section_add_2 {U : Set K} (h : s ∈ FilteredRationalSection τ U) (h' : s' ∈ FilteredRationalSection τ U) : s + s' ∈ FilteredRationalSection τ U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨m, u', c', hu', rfl⟩ := h'
  have := mem_filtered_section_of_step τ (U := U) (Sum.elim u u') (Sum.elim c c') fun i => Sum.casesOn i (fun i => hu ⟨i, rfl⟩) fun i => hu' ⟨i, rfl⟩
  rwa [valuation_bound_of_derivation_stability, Fintype.sum_sum_type] at this
theorem coeff_mem_span_of_filtered_section {U : Set K} (h : s ∈ FilteredRationalSection τ U) (γ : Fin q →₀ ℕ) : coeff γ s ∈ span F U := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  rw [valuation_bound_of_derivation_stability, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact smul_mem _ _ (subset_span (hu ⟨i, rfl⟩))
variable [Algebra k K] {U : Submodule k K} {n m : ℕ}
theorem mul_mem_filtered_rational_section (h : s ∈ FilteredRationalSection τ ((U ^ n :) : Set K)) (h' : s' ∈ FilteredRationalSection τ ((U ^ m :) : Set K)) : s * s' ∈ FilteredRationalSection τ ((U ^ (n + m) :) : Set K) := by
  obtain ⟨a, u, c, hu, rfl⟩ := h
  obtain ⟨b, u', c', hu', rfl⟩ := h'
  have := mem_filtered_section_of_step τ (U := ((U ^ (n + m) :) : Set K)) (fun p : Fin a × Fin b => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun p => by
    rw [pow_add]
    exact mul_mem_mul (hu ⟨p.1, rfl⟩) (hu' ⟨p.2, rfl⟩)
  have e : valuation_bound_of_derivation_stability τ u c * valuation_bound_of_derivation_stability τ u' c' = valuation_bound_of_derivation_stability τ (fun p : Fin a × Fin b => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [valuation_bound_of_derivation_stability, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  rwa [e]
variable (τ U) in
def ScaledAdjointPair_1 (n : ℕ) (g : MvPowerSeries (Fin q) K) : Prop := ∃ w : K, w ≠ 0 ∧ C w * g ∈ FilteredRationalSection τ ((U ^ n :) : Set K)
theorem ScaledAdjointPair_1.mul (h : ScaledAdjointPair_1 τ U n s) (h' : ScaledAdjointPair_1 τ U m s') : ScaledAdjointPair_1 τ U (n + m) (s * s') := by
  obtain ⟨w, wei_121, h⟩ := h
  obtain ⟨v, v0, h'⟩ := h'
  refine ⟨w * v, mul_ne_zero wei_121 v0, ?_⟩
  rw [map_mul, mul_mul_mul_comm]
  exact mul_mem_filtered_rational_section h h'
theorem scaled_adjoint_one (hU : U ≠ ⊥) (n : ℕ) : ScaledAdjointPair_1 τ U n 1 := by
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨u ^ n, pow_ne_zero _ u0, ?_⟩
  rw [mul_one]
  exact constant_mem_filtered_section τ (Submodule.pow_mem_pow U hu n)
theorem ScaledAdjointPair_1.mono (hU : U ≠ ⊥) (h : ScaledAdjointPair_1 τ U n s) (l : n ≤ m) : ScaledAdjointPair_1 τ U m s := by
  have := h.mul (scaled_adjoint_one hU (m - n))
  rwa [mul_one, Nat.add_sub_cancel' l] at this
theorem scaled_adjoint_pow (hU : U ≠ ⊥) {T : Set (MvPowerSeries (Fin q) K)} (h : ∀ g ∈ T, ScaledAdjointPair_1 τ U n g) (i : ℕ) : ∀ g ∈ T ^ i, ScaledAdjointPair_1 τ U (n * i) g := by
  induction i with
  | zero =>
    intro g hg
    rw [pow_zero] at hg
    rw [Set.mem_one.1 hg]
    exact scaled_adjoint_one hU _
  | succ i ih =>
    rw [pow_succ]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (ih a ha).mul (h b hb)
theorem fderiv_block_component (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] (h : U.FG) : FiniteDimensional F (span F (U : Set K)) := by
  obtain ⟨T, rfl⟩ := h
  rw [Submodule.span_span_of_tower]
  exact FiniteDimensional.span_finset F T
theorem exists_scaled_pair_var (gen : IntermediateField.adjoin k {a | ∃ g ∈ (U : Set K), ∃ g' ∈ (U : Set K), a = g / g'} = ⊤) {t : F} {i : Fin q}
    (e : τ t = C t + X i) : ∃ c, ScaledAdjointPair_1 τ U c (X i) := by
  obtain ⟨c, w, h1, h2, h3⟩ := tangent_minor_cross_identity U (a := algebraMap F K t) (by rw [gen]; exact IntermediateField.mem_top)
  refine ⟨c, w, h2, ?_⟩
  have e' : (C w * X i : MvPowerSeries (Fin q) K) = C w * MvPowerSeries.map (algebraMap F K) (τ t) + C (-(w * algebraMap F K t)) := by
    rw [e, map_add, map_C, map_X, map_neg, map_mul]
    ring
  rw [e']
  exact filtered_section_add_2 (const_mul_map_mem_section τ h1 t) (constant_mem_filtered_section τ ((U ^ c).neg_mem h3))
theorem filtered_section_linear_combination {ι : Type} [Fintype ι] (f : ι → MvPowerSeries (Fin q) K) (h : ∀ i, f i ∈ FilteredRationalSection τ (U : Set K)) : ∑ i, f i ∈ FilteredRationalSection τ (U : Set K) := by
  refine Finset.sum_induction f (fun x => x ∈ FilteredRationalSection τ (U : Set K)) (fun _ _ ha hb => filtered_section_add_2 ha hb) ?_ fun i _ => h i
  have := constant_mem_filtered_section τ (U := (U : Set K)) U.zero_mem
  rwa [map_zero] at this
theorem exists_finite_bihomogeneous_relations (eva_108 : U ≠ ⊥) (hq : 0 < q) {c a B j : ℕ} {S : Set (MvPowerSeries (Fin q) K)} (complexity_functional_splitting : S.Finite) (hS : ∀ g ∈ S, ScaledAdjointPair_1 τ U 1 g)
    (ho : ∀ g ∈ S, (a : ℕ∞) ≤ g.order) (hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), ScaledAdjointPair_1 τ U c g)
    (hB : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ^ B ≤ Ideal.span S) (hj : c * B ≤ j) :
    ∃ (n : ℕ) (g : Fin n → MvPowerSeries (Fin q) K), (∀ i, ScaledAdjointPair_1 τ U (2 * j) (g i)) ∧ compatible_level_coordinates g ∧ (a * j + q - 1).choose q ≤ n := by
  have hE : ∀ i < j, ∀ d < B, S ^ i * range (X : Fin q → MvPowerSeries (Fin q) K) ^ d ⊆ {g | ScaledAdjointPair_1 τ U (2 * j) g} := by
    intro i hi d hd z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hz
    have l : c * d ≤ c * B := Nat.mul_le_mul_left c hd.le
    have l' : 1 * i + c * d ≤ 2 * j := by omega
    exact ScaledAdjointPair_1.mono eva_108 (ScaledAdjointPair_1.mul (scaled_adjoint_pow eva_108 hS i x hx) (scaled_adjoint_pow eva_108 hY d y hy)) l'
  obtain ⟨n, g, h1, h2, h3⟩ := value_direct_sum_ge_log_card (K := K) (m := Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K))) exists_column_choice_for_det_product complexity_functional_splitting (finite_range _) rfl hB hE
  exact ⟨n, g, fun i => (h1 i).1, h2, low hq (a * j) (Ideal.span S ^ j) (valuation_pow_degree_le_of_total_degree_le ho j) g fun f => h3 f Submodule.mem_top⟩
theorem filtered_coordinate_finiteness [IsScalarTower k F K] (hU : U.FG) (hτ : ∀ f, constantCoeff (τ f) = f) {j : ℕ} (g : Fin n → MvPowerSeries (Fin q) K)
    (h1 : ∀ i, ScaledAdjointPair_1 τ U (2 * j) (g i)) (h2 : compatible_level_coordinates g) (fin : (leading_exponents τ ((U ^ (3 * j) :) : Set K)).Finite) :
    finrank F (span F ((U ^ j :) : Set K)) * n ≤ (leading_exponents τ ((U ^ (3 * j) :) : Set K)).ncard * finrank F (span F ((U ^ (3 * j) :) : Set K)) := by
  choose w wei_121 hw using h1
  have f1 := fderiv_block_component F (hU.pow j)
  have map_ring_bifiltration_exp_mul_exp := fderiv_block_component F (hU.pow (3 * j))
  obtain ⟨u, u1, -, mem_subfield_of_algebraic_sequence⟩ := Submodule.exists_fun_fin_finrank_span_eq F ((U ^ j :) : Set K)
  obtain ⟨τ', e⟩ : ∃ τ' : F →+* MvPowerSeries (Fin q) K, ∀ f, τ' f = MvPowerSeries.map (algebraMap F K) (τ f) :=
    ⟨(MvPowerSeries.map (algebraMap F K)).comp τ.toRingHom, fun _ => rfl⟩
  refine count_1 τ' (fun f => by rw [e, constantCoeff_map, hτ]) g h2 w wei_121 u mem_subfield_of_algebraic_sequence (span F ((U ^ (3 * j) :) : Set K))
    (FilteredRationalSection τ ((U ^ (3 * j) :) : Set K)) (fun c => filtered_section_linear_combination _ fun p => ?_) (fun s hs γ => coeff_mem_span_of_filtered_section hs γ) _ fin fun s hs γ a1 a2 => ⟨s, hs, a1, a2⟩
  rw [e, ← mul_assoc, mul_comm _ (C (u p.2)), show 3 * j = j + 2 * j by omega]
  exact mul_mem_filtered_rational_section (const_mul_map_mem_section τ (u1 p.2) (c p)) (hw p.1)
end

theorem valuation_one_of_integrality_criterion (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) : UniformBounds_1.intermediate_field_ideal_condition := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U ty hU eva_108 gen hq a N S hS hN
  have hX : ∀ i, ∃ c, ScaledAdjointPair_1 τ U c (X i) := fun i => exists_scaled_pair_var gen ((exists_unique_power_series_lift.1 k F ty.toOrthogonalTripotentDecomposition.fg (Fin q) t D ty.toOrthogonalTripotentDecomposition).2 τ ty i)
  choose c hc using hX
  have hY : ∀ g ∈ range (X : Fin q → MvPowerSeries (Fin q) K), ScaledAdjointPair_1 τ U (Finset.univ.sup c) g := by
    rintro _ ⟨i, rfl⟩
    exact (hc i).mono eva_108 (Finset.le_sup (f := c) (Finset.mem_univ i))
  have hS1 : ∀ g ∈ (S : Set (MvPowerSeries (Fin q) K)), ScaledAdjointPair_1 τ U 1 g := fun g hg => ⟨1, one_ne_zero, by
    rw [map_one, one_mul, pow_one]
    exact (hS g hg).1⟩
  have hr : Ideal.span (range (X : Fin q → MvPowerSeries (Fin q) K)) ≤ (Ideal.span (S : Set (MvPowerSeries (Fin q) K))).radical :=
    Ideal.span_le.2 (range_subset_iff.2 fun i => Ideal.mem_radical_iff.2 ⟨N, hN i⟩)
  obtain ⟨B, hB⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (Submodule.fg_span (finite_range _))
  refine (eventually_ge_atTop (Finset.univ.sup c * B)).mono fun j hj fin => ?_
  obtain ⟨n, g, h1, h2, l1⟩ := exists_finite_bihomogeneous_relations eva_108 hq S.finite_toSet hS1 (fun s hs => (hS s hs).2) hY hB hj
  unfold exi_111
  exact (Nat.mul_le_mul_left _ l1).trans (filtered_coordinate_finiteness hU ty.const g h1 h2 fin)

end UniformBounds_1.FormalSeriesSpan
