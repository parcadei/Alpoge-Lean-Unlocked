module
public import P.HasSubstOfPositiveIndices_M08740
public import P.NumberFieldCondition_M73365
public import P.ModularTorsionCoordinate_M25666
public import P.TripleIndices_M38574
import P.WittFiltrationFinsetProd_M22490
import P.PairedResidueIndexCases_M20311
import P.ExistsUniformLocalFactorBound_M47726
import P.DetMapIntCastReal_M66847
import P.ModularDiscriminantSmul_M92674
import P.PolynomialExtUpperHalfPlane_M48498

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private theorem prod_fixed_det_modular_ratios (ht : t ≠ 0) {N : ℕ} (hN : p ∣ N) {σ : ℍ} (hσ : 1 / 3 < σ.im) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t),
      (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N else 0) *
        (residue_modular_function 1 ψ σ / ModularForm.discriminant σ) ^ N =
      (p : ℂ) ^ (12 * N * (Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t ∧ ψ 1 0 = 0).card) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hg := IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t) fun ψ _ =>
    (IsMeromorphicUnitAtCusp.const (pow_ne_zero (if ψ 1 0 = 0 then 12 * N else 0) hp)).mul (meromorphic_unit_at_cusp_residue_quotient_pow 1 ψ hN)
  refine (hg.modular_identity_extension (M := 1) (fun g τ => ?_) (fun _ _ => rfl) mdifferentiable_const
    one_ne_zero (fun τ _ => (mul_one _).symm) hσ).trans ?_
  · have hb := mem_det_fiber_iff_mul_left_right (t := t) (U := g.1.map (↑))
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2 det_one
    refine (Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_).symm
    have h := congrArg (· ^ N) (discriminant_ratio_transform ((Finset.mem_filter.1 hψ).2 ▸ ht) g τ)
    simp only [mul_div_assoc, mul_pow, ← pow_mul, ite_mul, zero_mul] at h
    rw [Matrix.mul_one, h]
  · simp only [mul_one, Finset.prod_pow_eq_pow_sum, ← Finset.sum_filter, Finset.filter_filter,
      Finset.sum_const, smul_eq_mul, mul_comm (12 * N)]

private theorem prod_zpow_eq_zpow_sum_2 {ι : Type*} (s : Finset ι) (f : ι → ℤ) {x : ℂ} (hx : x ≠ 0) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private theorem eq_of_eventually_eq_at_cusp {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (h : ∀ᶠ τ in atImInfty, f τ = g τ) (τ : ℍ) : f τ = g τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 h
  obtain ⟨σ, hσ⟩ := (show ∀ᶠ z in atImInfty, Y < z.im from
    tendsto_comap.eventually (eventually_gt_atTop Y)).exists
  refine sub_eq_zero.1 (congrFun (eq_zero_of_frequently (τ := σ) (hf.sub hg)
    (Eventually.frequently ?_)) τ)
  filter_upwards [nhdsWithin_le_nhds
    ((isOpen_lt continuous_const continuous_im).mem_nhds hσ)] with z hz
  exact sub_eq_zero.2 (hY z (le_of_lt hz))

private theorem manifold_differentiable_prod {ι : Type*} {s : Finset ι} {f : ι → ℍ → ℂ} (h : ∀ i ∈ s, MDiff (f i)) :
    MDiff fun τ => ∏ i ∈ s, f i τ :=
  Finset.prod_fn s f ▸ MDifferentiable.prod h

private theorem mdifferentiable_modular_discriminant : MDiff modular_discriminant :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

private theorem eventually_discriminant_ne_at_infty (a : ℂ) : ∀ᶠ τ in atImInfty, modular_discriminant τ ≠ a :=
  (PolynomialMinor.norm_j_tendsto_at_top.eventually_ne_atTop ‖a‖).mono
    fun _ h h' => h (congrArg norm h')

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : residue_ring_mod_nat p → Fin r → Fin r → prime_complex_subring p} {R : residue_ring_mod_nat p → ℍ → ℍ → ℂ}

private theorem modular_family_mdiff (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (σ : ℍ) : MDiff (R ψ · σ) ∧ MDiff (R ψ σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  have e : R ψ = fun τ₁ τ₂ => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    funext τ₁ τ₂
    rw [← h.tensor ψ τ₁ τ₂ hψ, inv_mul_cancel_left₀ hn]
  have hb : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z : ℂ | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  simp only [e, mdifferentiable_iff, Function.comp_def]
  exact ⟨.const_mul (.fun_sum fun i _ => .fun_sum fun _ _ => ((hb i).const_mul _).mul_const _) _,
    .const_mul (.fun_sum fun _ _ => .fun_sum fun i _ => (hb i).const_mul _) _⟩

private theorem sum_over_determinant_fiber (blo_104 : modular_discriminant_surj_and_orbit_fibers) (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) : ∀ᶠ σ in atImInfty, ∀ τ : ℍ,
    ∏ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t), R ψ τ σ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
          (modular_discriminant τ - modular_discriminant (ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * matrix_residue_weight_1 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hN := H.dvd_and_le_of_modular_expansion.1
  obtain ⟨Y₁, h_loc_480⟩ := meromorphic_unit_at_cusp_exp_modular_pair H
  obtain ⟨Y₂, h_loc_1239⟩ := q_difference_discriminant_factorization (p := p) blo_104
  choose! u hu using h_loc_1239
  choose! C hC using h.agree
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine (atImInfty_mem _).2 ⟨(m₀ + 1) * |Y₂| + |Y₁| + 3 * |B| + 1, fun σ hσ => ?_⟩
  have hpos : 0 ≤ m₀ * |Y₂| ∧ 0 ≤ |Y₂| ∧ 0 ≤ |Y₁| ∧ 0 ≤ |B| := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity
  have h_ne_zero_819 : 1 / 3 < σ.im := by linarith
  have h_lt_1193 : Y₂ < σ.im := by linarith [le_abs_self Y₂]
  set O := Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t
  set ρ : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * (σ : ℂ) + x.2.1) / x.2.2)
  set e : ℕ × ℕ × ℕ → ℕ := fun x => (24 * matrix_residue_weight_1 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat
  set E := ∑ a ∈ Finset.Icc 1 m₀, if p ∣ a then zmod_residue_index t c a 0 a else 0
  have hρ : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ triple_indices k,
      (ρ x : ℂ) = (x.1 * (σ : ℂ) + x.2.1) / x.2.2 ∧ Y₂ < (ρ x).im := fun k hk x hx => by
    simp only [triple_indices, Finset.mem_Icc, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hk hx
    have ha : 0 < x.1 := Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)
    have hd : 0 < x.2.2 := Nat.zero_lt_of_lt hx.2.2
    refine ⟨(of_complex_affine_coe_and_im _ ha hd σ).1, ?_⟩
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hd' : (x.2.2 : ℝ) ≤ m₀ := by exact_mod_cast (by omega : x.2.2 ≤ m₀)
    rw [(of_complex_affine_coe_and_im _ ha hd σ).2, lt_div_iff₀ (by exact_mod_cast hd)]
    nlinarith [le_abs_self Y₂, σ.im_pos, (Nat.cast_nonneg x.2.2 : (0 : ℝ) ≤ _)]
  have hg := (IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := O) fun ψ hψ =>
    (((((meromorphic_unit_at_cusp_q_param_zpow (-residue_component_value 0 c ψ m₀)).mul (IsMeromorphicUnitAtCusp.const (zpow_ne_zero
      (-residue_component_value 1 c ψ m₀) (qParam_ne_zero (h := p) σ)))).mul (h_loc_480 σ
      (by linarith [le_abs_self Y₁]) ψ (Finset.mem_filter.1 hψ).2)).pow 24).mul
      (meromorphic_unit_at_cusp_residue_quotient_pow 0 ψ hN)).mul (IsMeromorphicUnitAtCusp.const (mul_ne_zero (pow_ne_zero
      (if ψ 1 0 = 0 then 12 * N₀ else 0) hp) ((meromorphic_unit_at_cusp_residue_quotient_pow 1 ψ hN).ne_zero σ h_ne_zero_819)))).mul
    ((IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := Finset.Icc 1 m₀) fun k hk => IsMeromorphicUnitAtCusp.witt_filtration_finset_prod (s := triple_indices k)
      fun x hx => (hu _ (hρ k hk x hx).2).1.pow (e x)).mul ((hu σ h_lt_1193).1.pow E))
  obtain ⟨g, h_arg_11927, hg⟩ := (⟨_, rfl, hg⟩ : ∃ g, g = _ ∧ IsMeromorphicUnitAtCusp p g _)
  set M : ℍ → ℂ := fun τ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
    (modular_discriminant τ - modular_discriminant (ρ x)) ^ e x with hM
  have h_loc_14898 : MDiff M := manifold_differentiable_prod fun _ _ => manifold_differentiable_prod fun _ _ =>
    (mdifferentiable_modular_discriminant.sub mdifferentiable_const).pow _
  have h_loc_13445 : MDiff fun τ => ∏ ψ ∈ O, R ψ τ σ :=
    manifold_differentiable_prod fun ψ hψ => (modular_family_mdiff h (Finset.mem_filter.1 hψ).2 σ).1
  have hrel : ∀ τ : ℍ, 1 / 3 < τ.im → modular_discriminant τ ≠ modular_discriminant σ → ∏ ψ ∈ O, R ψ τ σ = g τ * M τ := by
    intro τ hτ hj
    have hj' := sub_ne_zero.2 hj
    have h1 : ∏ ψ ∈ O, residue_kernel_1 c ψ m₀ τ σ ^ 24 = (∏ k ∈ Finset.Icc 1 m₀,
        ∏ x ∈ triple_indices k, u (ρ x) τ ^ e x) * M τ * (u σ τ * (modular_discriminant τ - modular_discriminant σ)) ^ E := by
      rw [← (hu σ h_lt_1193).2 τ hτ, hM, ← Finset.prod_mul_distrib]
      refine (residue_character_product_formula H _ _).trans (congrArg (· * _) (Finset.prod_congr rfl fun k hk => ?_))
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [← mul_pow, ← (hu _ (hρ k hk x hx).2).2 τ hτ, (hρ k hk x hx).1]
    have h2 : ∏ ψ ∈ O, (modular_discriminant τ - modular_discriminant σ) ^ residue_integer_value c ψ m₀ = (modular_discriminant τ - modular_discriminant σ) ^ E := by
      rw [prod_zpow_eq_zpow_sum_2 _ _ hj', residue_integer_value_eq_divisor_sum H, zpow_natCast]
    rw [mul_pow, ← mul_assoc, mul_right_comm _ (M τ), ← h2,
      ← div_eq_iff (h2 ▸ pow_ne_zero _ hj'), ← Finset.prod_div_distrib] at h1
    simp only [h_arg_11927]
    rw [mul_assoc, ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ => ?_
    rw [hC ψ (Finset.mem_filter.1 hψ).2 τ σ
      ((hB ⟨ψ, rfl⟩).trans_lt (by nlinarith [le_abs_self B])) hj, two_variable_modular_kernel, residue_kernel,
      mul_div_mul_comm]
    ring
  have first_period_eq : ∀ᶠ τ in atImInfty, M τ * (modular_discriminant τ - modular_discriminant σ) ≠ 0 := by
    filter_upwards [eventually_discriminant_ne_at_infty (modular_discriminant σ), (eventually_all_finset (Finset.Icc 1 m₀)).2
      fun k _ => (eventually_all_finset (triple_indices k)).2 fun x _ =>
        eventually_discriminant_ne_at_infty (modular_discriminant (ρ x))] with τ h₁ h₂
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => Finset.prod_ne_zero_iff.2 fun x hx =>
      pow_ne_zero _ (sub_ne_zero.2 (h₂ k hk x hx))) (sub_ne_zero.2 h₁)
  have h_mem_2490 := fun τ => hg.modular_identity_extension (τ := τ)
    (N := fun τ => (∏ ψ ∈ O, R ψ τ σ) * (modular_discriminant τ - modular_discriminant σ)) (M := fun τ => M τ * (modular_discriminant τ - modular_discriminant σ))
    (fun γ τ => ?_) (fun γ τ => by simp only [hM, modular_discriminant_smul])
    (h_loc_14898.mul (mdifferentiable_modular_discriminant.sub mdifferentiable_const))
    (fun h0 => by simpa [congrFun h0] using first_period_eq.exists) fun τ hτ => ?_
  · refine eq_of_eventually_eq_at_cusp h_loc_13445 (mdifferentiable_const.mul h_loc_14898) ?_
    filter_upwards [eventually_discriminant_ne_at_infty (modular_discriminant σ),
      (tendsto_comap (f := im)).eventually (eventually_gt_atTop (1 / 3))] with τ h₁ h₂
    rw [hrel τ h₂ h₁, h_mem_2490 τ h₂, ← prod_fixed_det_modular_ratios ht hN h_ne_zero_819]
    congr 1
    have h1 := residue_character_product_formula H 0 σ
    have h2 : ∀ ψ : residue_ring_mod_nat p, ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
        (qParam p σ ^ d - ZMod.stdAddChar b * 0 ^ a) ^ residue_character_sum c ψ a b d =
          qParam p σ ^ residue_component_value 1 c ψ m₀ := fun ψ => by
      simp only [residue_component_value, ← prod_zpow_eq_zpow_sum_2 _ _ (qParam_ne_zero (h := p) σ)]
      refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d _ =>
        Finset.prod_congr rfl fun b _ => ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 ha).1), mul_zero, sub_zero,
        ite_eq_right one_ne_zero, _root_.zpow_mul, zpow_natCast]
    simp only [h2, zero_pow (Fact.out : p.Prime).ne_zero] at h1
    rw [Finset.prod_congr rfl fun k hk => Finset.prod_congr rfl fun x hx => by
      rw [(hρ k hk x hx).1], ← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    have := zpow_ne_zero (residue_component_value 1 c ψ m₀) (qParam_ne_zero (h := p) σ)
    rw [_root_.zpow_neg]
    field_simp
  · have hb := mem_det_fiber_iff_mul_left_right (t := t) (V := γ.1.map (↑)) det_one
      (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).2
    rw [modular_discriminant_smul, Finset.prod_bijective _ hb.1 hb.2 fun ψ hψ => ?_]
    rw [Matrix.one_mul]
    exact (h.filtration_transport_of_isometry ψ γ 1 τ σ (Finset.mem_filter.1 hψ).2).2
  · by_cases hj : modular_discriminant τ = modular_discriminant σ
    · simp [hj]
    · rw [hrel τ hτ hj, mul_assoc]

theorem PrimeKernelExpansionData.prod_eq (blo_104 : modular_discriminant_surj_and_orbit_fibers) (H : modular_expansion_condition_1 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : PrimeKernelExpansionData c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ) :
    ∏ ψ ∈ Finset.univ.filter (fun ψ : residue_ring_mod_nat p => ψ.det = t), R ψ τ₁ τ₂ =
      (p : ℂ) ^ (12 * N₀ * (Finset.univ.filter fun ψ : residue_ring_mod_nat p => ψ.det = t ∧ ψ 1 0 = 0).card) *
        ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ triple_indices k,
          (modular_discriminant τ₁ - modular_discriminant (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))) ^
            (24 * matrix_residue_weight_1 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat := by
  refine eq_of_eventually_eq_at_cusp (manifold_differentiable_prod fun ψ hψ =>
    (modular_family_mdiff h (Finset.mem_filter.1 hψ).2 τ₁).2) (mdifferentiable_const.mul
      (manifold_differentiable_prod fun k hk => manifold_differentiable_prod fun x hx => ?_))
    ((sum_over_determinant_fiber blo_104 H ht h).mono fun σ hσ => hσ τ₁) τ₂
  simp only [triple_indices, Finset.mem_Icc, Finset.mem_filter] at hk hx
  exact (mdifferentiable_const.sub (mdifferentiable_modular_discriminant.comp (mdiff_affine_upper_half_plane _
    (Nat.pos_of_mul_pos_right (hx.2.1 ▸ hk.1)) (Nat.zero_lt_of_lt hx.2.2)))).pow _

end Corollaries_1
