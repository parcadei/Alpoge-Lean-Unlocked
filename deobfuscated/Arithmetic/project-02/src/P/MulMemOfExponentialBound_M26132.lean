import P.PackingPolynomialRelation_M55273

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma boundary_flags_id (U : BoundaryClosedFlags X n) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_coordinate_id {d : ℕ} {y : X → Space_1 d} (hy : Continuous y) : pullback_coordinate_condition y (id : X → X) := by
  refine ⟨⟨Space_1 d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (Space_1 d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_on_flag_alpha (U : BoundaryClosedFlags X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => exists_bounded_radical_certificate (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma continuous_on_sum_norm_sq {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (sq_le_sum_norm_pow_sq s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma bounded_reduction_radical_certificate {d : ℕ} (v : Space_1 (d + 2)) (wed_100 : v 1 = 1) : 1 ≤ exists_bounded_radical_certificate v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [wed_100] using h

private lemma derivation_coordinate_membership_transfer (U : BoundaryClosedFlags X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.derivation_coordinate_valuation φ) : f ∈ U.derivation_coordinate_valuation φ' := by
  obtain ⟨integral_of_derivation_valuation_bounds, zero, C, hC⟩ := hf
  refine ⟨integral_of_derivation_valuation_bounds, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma mul_mem_of_exponential_bound (U : BoundaryClosedFlags X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.derivation_coordinate_valuation φ) (hg : g ∈ U.derivation_coordinate_valuation φ') :
    f * g ∈ U.derivation_coordinate_valuation (φ + φ') := by
  obtain ⟨integral_of_derivation_valuation_bounds, zero, C, hC⟩ := hf
  obtain ⟨differentiable_germ_comp_matrix, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (integral_of_derivation_valuation_bounds O σ hσ).mul (differentiable_germ_comp_matrix O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma pow_mem_derivation_coordinate_valuation_smul (U : BoundaryClosedFlags X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.derivation_coordinate_valuation φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.derivation_coordinate_valuation ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine derivation_coordinate_membership_transfer U (fun x _ => le_of_eq ?_) (mul_mem_of_exponential_bound U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem finite_set_valuation_continuity : continuous_valuation_condition := by
  intro exists_bihomogeneous_coordinates adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have analytic_family_specialization_1 := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1
  have h_ne_zero_999 : ∀ x, 0 ≤ exists_bounded_degree_map y x := fun x => Real.log_nonneg (bounded_reduction_radical_certificate (y x) ((hy.2.1 x).2.2))
  have h_loc_9247 : Continuous (exists_bounded_degree_map y) := by
    have : Continuous fun x => exists_bounded_radical_certificate (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (bounded_reduction_radical_certificate (y x) ((hy.2.1 x).2.2))).ne'
  have h_loc_20864 : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (sq_le_sum_norm_pow_sq W) U.Ω := continuous_on_sum_norm_sq fun i => analytic_family_specialization_1.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (sq_le_sum_norm_pow_sq W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (continuous_on_flag_alpha U analytic_family_specialization_1.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have h_mem_1226 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, h_loc_15711⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, h_loc_23095⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - exists_bounded_degree_map y) + exists_bounded_degree_map y with hΛ
  have h_cont_85 : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (h_loc_20864.sub h_loc_9247.continuousOn)).add h_loc_9247.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz eva_108
    obtain ⟨x, hx⟩ := Function.ne_iff.1 eva_108
    exact ⟨x, by_contra fun h_mem_1366 => hx (hz x h_mem_1366), hx⟩
  obtain ⟨x₂, hx₂, h_ne_36⟩ := support h₂ hh₂.2.1 h_loc_23095
  have dense := (analytic_family_specialization_1.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 h_loc_15711)).1 hx₂
  have mab_100 : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (analytic_family_specialization_1.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne h_ne_36
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (mab_100.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, h_arg_14430, h_mem_323, h_arg_3162⟩ := ev.exists
  have h_loc_23148 : U.EffectiveForm_1 Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine derivation_coordinate_membership_transfer U (fun x hx => ?_) (mul_mem_of_exponential_bound U (pow_mem_derivation_coordinate_valuation_smul U hh₁ _ (by positivity))
        (pow_mem_derivation_coordinate_valuation_smul U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := h_ne_zero_999 x
      have hlo_172 : (q : ℝ) * (1 / q) = 1 := by field_simp
      have h_loc_19743 : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - exists_bounded_degree_map y x) + exists_bounded_degree_map y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - exists_bounded_degree_map y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * exists_bounded_degree_map y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * exists_bounded_degree_map y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, hlo_172,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * exists_bounded_degree_map y x * h_loc_19743
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ h_arg_3162) (pow_ne_zero _ h_arg_14430) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb h_cont_85 h_loc_23148
  have noe_100 : U.exists_spanning_families_of_power_bound (U.exists_simultaneous_valuation_witness y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.derivation_coordinate_valuation (κ + U.exists_simultaneous_valuation_witness y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (boundary_flags_id U) (continuous_coordinate_id hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • exists_bounded_degree_map y = U.exists_simultaneous_valuation_witness y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, BoundaryClosedFlags.exists_simultaneous_valuation_witness, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.exists_simultaneous_valuation_witness y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • exists_bounded_degree_map y := by
    funext x
    simp only [hM, BoundaryClosedFlags.exists_simultaneous_valuation_witness, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ noe_100 hg, hg0⟩

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
