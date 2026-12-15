import P.DirectionalValuationData_M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.continuous_derivative_condition_4.ProjectiveChartData
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem differentiable_germ_add_1 {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f)
    (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm (fun x => f x + g x) :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private theorem differentiable_point_germ_mul_1 {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f)
    (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm (fun x => f x * g x) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private theorem differentiable_point_germ_const {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n} (t : ℂ) :
    U.DifferentiablePointGerm (fun _ => t) :=
  fun _ _ _ => differentiableOn_const t

private theorem differentiable_germ_linear_combination_3 {n : ℕ} {X ι : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, U.DifferentiablePointGerm (f i)) : U.DifferentiablePointGerm (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using differentiable_point_germ_const (U := U) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact differentiable_germ_add_1 (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem differentiable_point_germ {n : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X (n + 1)} (a : Space_1 (n + 1)) :
    U.DifferentiablePointGerm (U.gram_form_eq_quadratic_of_sum a) := by
  intro O σ hσ
  have hd : Differentiable ℂ (fun ξ : Space_1 (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) := by
    fun_prop
  refine hd.differentiableOn.congr fun ξ hξ => ?_
  simp only [Function.comp, BoundaryClosedFlags.gram_form_eq_quadratic_of_sum, (hσ.2.2 ξ hξ).2]

private def exists_simultaneous_valuation_witness {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) : ℂ := ∑ i, c i * W i x

private theorem differentiable_germ_linear_combination_1 {n r : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X n} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.DifferentiablePointGerm (W i)) (c : Fin r → ℂ) : U.DifferentiablePointGerm (exists_simultaneous_valuation_witness W c) :=
  differentiable_germ_linear_combination_3 Finset.univ fun i _ => differentiable_point_germ_mul_1 (differentiable_point_germ_const (c i)) (hW i)

private theorem valuation_witness_sum_smul {X ι : Type} {r : ℕ} (W : Fin r → X → ℂ) (s : Finset ι) (t : ι → ℂ)
    (v : ι → Fin r → ℂ) (x : X) : exists_simultaneous_valuation_witness W (∑ j ∈ s, t j • v j) x = ∑ j ∈ s, t j * exists_simultaneous_valuation_witness W (v j) x := by
  simp only [exists_simultaneous_valuation_witness, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem linear_combination_norm_sq_le {X : Type} {r : ℕ} (W : Fin r → X → ℂ) (c : Fin r → ℂ) (x : X) :
    ‖exists_simultaneous_valuation_witness W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * sq_le_sum_norm_pow_sq W x := by
  have h1 : ‖exists_simultaneous_valuation_witness W c x‖ ≤ ∑ i, ‖c i‖ * ‖W i x‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c i‖) (fun i => ‖W i x‖)
  calc ‖exists_simultaneous_valuation_witness W c x‖ ^ 2 ≤ (∑ i, ‖c i‖ * ‖W i x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

private def vanishing_coeff_submodule {n r : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (W : Fin r → X → ℂ)
    (a : Space_1 (n + 1)) (u : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {y | ∃ g, U.DifferentiablePointGerm g ∧ ∀ x ∈ U.Ω, exists_simultaneous_valuation_witness W y x = U.gram_form_eq_quadratic_of_sum a x ^ u * g x}
  add_mem' := by
    rintro y y' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    refine ⟨fun x => g x + g' x, differentiable_germ_add_1 hg hg', fun x hx => ?_⟩
    have e : exists_simultaneous_valuation_witness W (y + y') x = exists_simultaneous_valuation_witness W y x + exists_simultaneous_valuation_witness W y' x := by
      simp [exists_simultaneous_valuation_witness, add_mul, Finset.sum_add_distrib]
    rw [e, h x hx, h' x hx]
    ring
  zero_mem' := ⟨fun _ => 0, differentiable_point_germ_const 0, fun x _ => by simp [exists_simultaneous_valuation_witness]⟩
  smul_mem' := by
    rintro t y ⟨g, hg, h⟩
    refine ⟨fun x => t * g x, differentiable_point_germ_mul_1 (differentiable_point_germ_const t) hg, fun x hx => ?_⟩
    have e : exists_simultaneous_valuation_witness W (t • y) x = t * exists_simultaneous_valuation_witness W y x := by simp [exists_simultaneous_valuation_witness, Finset.mul_sum, mul_assoc]
    rw [e, h x hx]
    ring

private theorem linear_combination_factorization {n r : ℕ} {X : Type} [TopologicalSpace X] {U : BoundaryClosedFlags X (n + 1)}
    {W : Fin r → X → ℂ} {a : Space_1 (n + 1)} {u : ℕ} {y : Fin r → ℂ} :
    y ∈ vanishing_coeff_submodule U W a u ↔ ∃ g, U.DifferentiablePointGerm g ∧ ∀ x ∈ U.Ω, exists_simultaneous_valuation_witness W y x = U.gram_form_eq_quadratic_of_sum a x ^ u * g x :=
  Iff.rfl

private theorem ceil_multiple_bounds {k : ℕ} (hk : 0 < k) (u : ℕ) :
    u ≤ k * ((u + k - 1) / k) ∧ k * ((u + k - 1) / k) < u + k := by
  have h1 := Nat.div_add_mod (u + k - 1) k
  have h2 := Nat.mod_lt (u + k - 1) hk
  generalize k * ((u + k - 1) / k) = t at *
  generalize (u + k - 1) % k = q at *
  omega

private theorem eq_of_mod_and_ceil_div_eq {k u u' : ℕ} (hk : 0 < k) (orbit_height : u % k = u' % k)
    (hw : (u + k - 1) / k = (u' + k - 1) / k) : u = u' := by
  have hle : ∀ {x y : ℕ}, x % k = y % k → x < y + k → x / k ≤ y / k := by
    intro x y hxy h
    have ex := Nat.div_add_mod x k
    have specialize_coefficients := Nat.div_add_mod y k
    have hlt : k * (x / k) < k * (y / k + 1) := by
      rw [mul_add, mul_one]
      generalize k * (x / k) = s at *
      generalize k * (y / k) = s' at *
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left hlt)
  obtain ⟨h1, h2⟩ := ceil_multiple_bounds hk u
  obtain ⟨h_loc_21736, h2'⟩ := ceil_multiple_bounds hk u'
  rw [hw] at h1 h2
  have hq : u / k = u' / k := le_antisymm (hle orbit_height (by omega)) (hle orbit_height.symm (by omega))
  rw [← Nat.div_add_mod u k, ← Nat.div_add_mod u' k, hq, orbit_height]

theorem independent_germs_power_condition (c : IntegralityAndDegreeGrowthBounds) {n k r : ℕ} {X : Type} [TopologicalSpace X]
    {U : BoundaryClosedFlags X (n + 1)} {W : Fin r → X → ℂ} {a : Space_1 (n + 1)} (hU : U.radial_contraction_condition) (ha : (U.slice a).Δ ≠ 0)
    (hk : 0 < k) (hW : ∀ i, U.DifferentiablePointGerm (W i)) (hind : LinearIndependent ℂ (fun i => U.Ω.indicator (W i))) :
    ∃ (N : ℕ) (w u m : Fin N → ℕ) (g : ∀ i, Fin (m i) → X → ℂ) (C : ℝ), Function.Injective w ∧
      (∀ i, u i ≤ k * w i ∧ k * w i < u i + k) ∧ (∀ i j, U.DifferentiablePointGerm (g i j)) ∧
      (∀ i, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (g i j))) ∧
      (∀ i, ∀ x ∈ U.Ω, ‖U.gram_form_eq_quadratic_of_sum a x‖ ^ (2 * u i) * sq_le_sum_norm_pow_sq (g i) x ≤ C * sq_le_sum_norm_pow_sq W x) ∧ r ≤ k * ∑ i, m i := by
  classical
  set A := vanishing_coeff_submodule U W a
  have hmono : ∀ u, A (u + 1) ≤ A u := by
    rintro u y ⟨g, hg, h⟩
    exact ⟨fun x => U.gram_form_eq_quadratic_of_sum a x * g x, differentiable_point_germ_mul_1 (differentiable_point_germ a) hg, fun x hx => by rw [h x hx]; ring⟩
  have hanti : Antitone A := antitone_nat_of_succ_le hmono
  have house_zero_2 : ∀ y : Fin r → ℂ, (∀ x ∈ U.Ω, exists_simultaneous_valuation_witness W y x = 0) → y = 0 := by
    intro y hy
    refine funext ((Fintype.linearIndependent_iff.1 hind) y ?_)
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hx : x ∈ U.Ω
    · simpa [Set.indicator_of_mem hx, exists_simultaneous_valuation_witness] using hy x hx
    · simp [Set.indicator_of_notMem hx]
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, Module.finrank ℂ (A N) ≤ Module.finrank ℂ (A u) := by
    have hex : ∃ m, ∃ u, Module.finrank ℂ (A u) = m := ⟨_, 0, rfl⟩
    obtain ⟨N, h_loc_4948⟩ := Nat.find_spec hex
    exact ⟨N, fun u => h_loc_4948 ▸ Nat.find_min' hex ⟨u, rfl⟩⟩
  have hbot : A N = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have szp_100 : ∀ u, y ∈ A u := by
      intro u
      rcases le_total u N with h | h
      · exact hanti h hy
      · rw [Submodule.eq_of_le_of_finrank_le (hanti h) (hN u)]
        exact hy
    rw [Submodule.mem_bot]
    exact house_zero_2 y ((c.arithmetic_polynomial_condition_18 n X U a (exists_simultaneous_valuation_witness W y) hU (differentiable_germ_linear_combination_1 hW y)).2.2 ha fun u => szp_100 u)
  have hQ : ∀ u, ∃ Q : Submodule ℂ (Fin r → ℂ), Q ≤ A u ∧ Disjoint Q (A (u + 1)) ∧
      Module.finrank ℂ Q + Module.finrank ℂ (A (u + 1)) = Module.finrank ℂ (A u) := by
    intro u
    obtain ⟨Q₀, h_monic_37⟩ := Submodule.exists_isCompl (A (u + 1))
    have hdis : Disjoint (Q₀ ⊓ A u) (A (u + 1)) := Disjoint.mono_left inf_le_left h_monic_37.disjoint.symm
    refine ⟨Q₀ ⊓ A u, inf_le_right, hdis, ?_⟩
    have hsup : Q₀ ⊓ A u ⊔ A (u + 1) = A u := by
      rw [sup_comm, ← sup_inf_assoc_of_le Q₀ (hmono u), h_monic_37.sup_eq_top, top_inf_eq]
    have := Submodule.finrank_sup_add_finrank_inf_eq (Q₀ ⊓ A u) (A (u + 1))
    rw [hsup, hdis.eq_bot, finrank_bot, add_zero] at this
    exact this.symm
  choose Q h_mem_608 h_arg_13938 h_arg_3010 using hQ
  have hg : ∀ u (j : Fin (Module.finrank ℂ (Q u))), ∃ g, U.DifferentiablePointGerm g ∧
      ∀ x ∈ U.Ω, exists_simultaneous_valuation_witness W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x = U.gram_form_eq_quadratic_of_sum a x ^ u * g x :=
    fun u j => linear_combination_factorization.1 (h_mem_608 u (Module.finBasis ℂ (Q u) j).2)
  choose invariant_eq_prod_one_sub_sq hgf h_arg_14456 using hg
  have h_diff_7 : ∀ u, LinearIndependent ℂ (fun j => (U.slice a).Ω.indicator (invariant_eq_prod_one_sub_sq u j)) := by
    intro u
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hh : ∀ x ∈ (U.slice a).Ω, (fun x => ∑ j, t j * invariant_eq_prod_one_sub_sq u j x) x = 0 := by
      intro x hx
      have := congr_fun ht x
      simpa [Finset.sum_apply, Set.indicator_of_mem hx] using this
    obtain ⟨g', hg', h_loc_13251⟩ := (c.arithmetic_polynomial_condition_18 n X U a _ hU
      (differentiable_germ_linear_combination_3 Finset.univ fun j _ => differentiable_point_germ_mul_1 (differentiable_point_germ_const (t j)) (hgf u j))).2.1 hh
    set y : Fin r → ℂ := ∑ j, t j • (Module.finBasis ℂ (Q u) j : Fin r → ℂ) with hy
    have hyA : y ∈ A (u + 1) := by
      refine ⟨g', hg', fun x hx => ?_⟩
      have e := h_loc_13251 x hx
      rw [hy, valuation_witness_sum_smul]
      simp_rw [h_arg_14456 u _ x hx]
      rw [show ∑ j, t j * (U.gram_form_eq_quadratic_of_sum a x ^ u * invariant_eq_prod_one_sub_sq u j x) = U.gram_form_eq_quadratic_of_sum a x ^ u * ∑ j, t j * invariant_eq_prod_one_sub_sq u j x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, e]
      ring
    have h_loc_22216 : y ∈ Q u := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Module.finBasis ℂ (Q u) j).2
    have hy0 : y = 0 := Submodule.disjoint_def.1 (h_arg_13938 u) y h_loc_22216 hyA
    have hsum : ∑ j, t j • Module.finBasis ℂ (Q u) j = 0 := by
      apply Subtype.ext
      simpa [hy] using hy0
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℂ (Q u)).linearIndependent t hsum
  have hbound : ∀ u, ∀ x ∈ U.Ω, ‖U.gram_form_eq_quadratic_of_sum a x‖ ^ (2 * u) * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (invariant_eq_prod_one_sub_sq u) x ≤
      (∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2) * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq W x := by
    intro u x hx
    have e : ‖U.gram_form_eq_quadratic_of_sum a x‖ ^ (2 * u) * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq (invariant_eq_prod_one_sub_sq u) x =
        ∑ j, ‖exists_simultaneous_valuation_witness W (Module.finBasis ℂ (Q u) j : Fin r → ℂ) x‖ ^ 2 := by
      simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h_arg_14456 u j x hx, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => linear_combination_norm_sq_le W _ x
  have h_mem_1115 : ∀ M, ∑ u ∈ Finset.range M, Module.finrank ℂ (Q u) + Module.finrank ℂ (A M) = r := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      have htop : A 0 = ⊤ := by
        rw [eq_top_iff]
        intro y _
        exact ⟨exists_simultaneous_valuation_witness W y, differentiable_germ_linear_combination_1 hW y, fun x _ => by simp⟩
      rw [htop, finrank_top, Module.finrank_fin_fun]
    | succ M ih => rw [Finset.sum_range_succ, add_assoc, h_arg_3010 M, ih]
  have h_loc_10212 : ∑ u ∈ Finset.range N, Module.finrank ℂ (Q u) = r := by
    have := h_mem_1115 N
    rw [hbot, finrank_bot, add_zero] at this
    exact this
  set mm : ℕ → ℕ := fun u => Module.finrank ℂ (Q u)
  have hlo_133 : ∑ ρ ∈ Finset.range k, ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u = r := by
    rw [Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_range.2 (Nat.mod_lt u hk))]
    exact h_loc_10212
  obtain ⟨ρ, -, hρr⟩ : ∃ ρ ∈ Finset.range k,
      r ≤ k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u := by
    refine Finset.exists_le_of_sum_le (f := fun _ => r)
      (g := fun ρ => k * ∑ u ∈ (Finset.range N).filter (fun u => u % k = ρ), mm u)
      (Finset.nonempty_range_iff.2 hk.ne') ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hlo_133]
  set T := (Finset.range N).filter (fun u => u % k = ρ)
  set SeparatingPolynomialData : ℕ → ℝ := fun u => ∑ j, ∑ i, ‖(Module.finBasis ℂ (Q u) j : Fin r → ℂ) i‖ ^ 2
  have h_loc_20883 : ∀ i : Fin T.card, (T.equivFin.symm i : ℕ) % k = ρ := fun i =>
    (Finset.mem_filter.1 (T.equivFin.symm i).2).2
  refine ⟨T.card, fun i => ((T.equivFin.symm i : ℕ) + k - 1) / k, fun i => T.equivFin.symm i,
    fun i => mm (T.equivFin.symm i), fun i => invariant_eq_prod_one_sub_sq (T.equivFin.symm i), ∑ u ∈ T, SeparatingPolynomialData u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    have := eq_of_mod_and_ceil_div_eq hk ((h_loc_20883 i).trans (h_loc_20883 i').symm) h
    exact T.equivFin.symm.injective (Subtype.ext this)
  · exact fun i => ceil_multiple_bounds hk _
  · exact fun i j => hgf _ j
  · exact fun i => h_diff_7 _
  · intro i x hx
    refine (hbound _ x hx).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Finset.single_le_sum (f := SeparatingPolynomialData) (fun u _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun i _ => sq_nonneg _) (T.equivFin.symm i).2
    · simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · calc r ≤ k * ∑ u ∈ T, mm u := hρr
      _ = k * ∑ i : Fin T.card, mm (T.equivFin.symm i) := by
        rw [Equiv.sum_comp T.equivFin.symm (fun x : T => mm x), Finset.sum_coe_sort T mm]

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.continuous_derivative_condition_4.ProjectiveChartData
