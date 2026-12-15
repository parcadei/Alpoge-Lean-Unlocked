import P.MollifySupportAndFderiv_M13943

set_option autoImplicit false
noncomputable section
namespace Ana_100.ContinuousMeasurability.MeasureContinuity
open MvPolynomial MeasureTheory Filter Topology Set Ana_100.A
variable {ι : Type}

theorem mem_zero_locus_iff {p : Ideal (PadicComplexValuation ι)} {x : ι → ℂ} : x ∈ period_solution_locus p ↔ ∀ g ∈ p, eval x g = 0 := Iff.rfl

theorem exists_bezout_on_zero_locus [Finite ι] {p : Ideal (PadicComplexValuation ι)} (hp : p.IsPrime) (g : PadicComplexValuation ι) (h : ∀ x ∈ period_solution_locus p, eval x g = 0) : g ∈ p := by
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) p]
  exact h

theorem exists_integer_basis_of_coeff_bound {p : Ideal (PadicComplexValuation ι)} (hp : p.IsPrime) : (gen p).HasBasis (· ∉ p) fun g => {x ∈ period_solution_locus p | eval x g ≠ 0} :=
  hasBasis_biInf_principal' (fun a ha b hb => ⟨a * b, fun h => (hp.mem_or_mem h).elim ha hb,
    fun _ h => ⟨h.1, fun e => h.2 (by rw [map_mul, e, zero_mul])⟩, fun _ h => ⟨h.1, fun e => h.2 (by rw [map_mul, e, mul_zero])⟩⟩)
    ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top⟩

theorem exists_complementary_rank_minor {κ : Type} [Fintype κ] [DecidableEq κ] {T : Set (κ → ℂ)} (h : ∀ v : κ → ℂ, (∀ y ∈ T, ∑ i, v i * y i = 0) → v = 0) :
    ∃ y : κ → κ → ℂ, (∀ i, y i ∈ T) ∧ (Matrix.of y).det ≠ 0 := by
  have sp : Submodule.span ℂ T = ⊤ := by
    by_contra n
    obtain ⟨φ, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e : ∀ x, φ x = ∑ i, (φ fun j => if i = j then 1 else 0) * x i := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := h _ fun y hy => (e y).symm.trans (k (Submodule.subset_span hy))
    exact n (LinearMap.ext fun x => (e x).trans (Finset.sum_eq_zero fun i _ => by rw [congrFun this i, Pi.zero_apply, zero_mul]))
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ T
  let B : Module.Basis b ℂ (κ → ℂ) := Module.Basis.mk li (by rw [Subtype.range_coe, e, sp])
  let σ := (Pi.basisFun ℂ κ).indexEquiv B
  exact ⟨fun i => σ i, fun i => hb (σ i).2,
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp σ σ.injective))).ne_zero⟩

theorem eval_frobenius_scaling (τ : ProductFieldAutomorphism) (x : ι → ℂ) (g : PadicComplexValuation ι) : eval (τ ∘ x) (map (τ : ℂ →+* ℂ) g) = τ (eval x g) :=
  (MvPolynomial.map_eval (τ : ℂ →+* ℂ) x g).symm

theorem eval_refinement_comp_aut {κ : Type} (s : κ → PadicComplexValuation ι) (τ : ProductFieldAutomorphism) (x : ι → ℂ) : ev (exists_ring_maps_with_nilpotent_images τ s) (τ ∘ x) = τ ∘ ev s x := by
  funext k
  simp only [ev, exists_ring_maps_with_nilpotent_images, Function.comp_apply, eval_frobenius_scaling]

theorem solution_locus_transport (τ : ProductFieldAutomorphism) (p : Ideal (PadicComplexValuation ι)) : period_solution_locus (transport_ideal τ p) = (τ ∘ ·) '' period_solution_locus p := by
  have k : ∀ x, τ ∘ x ∈ period_solution_locus (transport_ideal τ p) ↔ x ∈ period_solution_locus p := fun x => by
    refine Ideal.map_le_iff_le_comap.trans (forall₂_congr fun g _ => ?_)
    change eval (τ ∘ x) (map (τ : ℂ →+* ℂ) g) = 0 ↔ eval x g = 0
    rw [eval_frobenius_scaling, map_eq_zero]
  ext x
  refine ⟨fun h => ?_, fun ⟨y, hy, e⟩ => e ▸ (k y).2 hy⟩
  have e : τ ∘ τ.symm ∘ x = x := funext fun i => τ.apply_symm_apply _
  exact ⟨τ.symm ∘ x, (k _).1 (e.symm ▸ h), e⟩

theorem continuous_eval_of_family {κ : Type} (s : κ → PadicComplexValuation ι) : Continuous (ev s) := continuous_pi fun k => MvPolynomial.continuous_eval (s k)

theorem low {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) : Real.exp (-t) * max a b ≤ max (Real.exp (-t) * a) b := by
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le_max le_rfl (mul_le_of_le_one_left hb (Real.exp_le_one_iff.2 (by linarith)))

theorem mat_100 {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : Real.log (max a b) - Real.log (max (Real.exp (-t) * a) b) ∈ Icc 0 t := by
  rcases (le_max_of_le_left ha : 0 ≤ max a b).eq_or_lt with e | e
  · have a0 : a = 0 := le_antisymm ((le_max_left a b).trans e.ge) ha
    simp [a0, ht]
  · have p := mul_pos (Real.exp_pos (-t)) e
    have l := Real.log_le_log p (low hb ht)
    have u := Real.log_le_log (p.trans_le (low hb ht))
      (max_le_max (mul_le_of_le_one_left ha (Real.exp_le_one_iff.2 (by linarith : -t ≤ 0))) (le_refl b))
    rw [Real.log_mul (Real.exp_pos _).ne' e.ne', Real.log_exp] at l
    constructor <;> linarith

theorem measurable_log_max_norm_sub_log_scaled_max {Y : Type} [MeasurableSpace Y] {n : ℕ} {a b : Y → Fin n → ℂ} (map_tensor_action_1 : Measurable a) (combine_algebra_blocks : Measurable b) (c : ℝ) :
    Measurable fun y => Real.log (max ‖a y‖ ‖b y‖) - Real.log (max (c * ‖a y‖) ‖b y‖) :=
  (map_tensor_action_1.norm.max combine_algebra_blocks.norm).log.sub ((map_tensor_action_1.norm.const_mul c).max combine_algebra_blocks.norm).log

theorem measurable_aut_comp {κ : Type} (v : κ → ℂ) : Measurable fun τ : ProductFieldAutomorphism => τ ∘ v :=
  Measurable.of_eval fun k => (measurable_pi_apply (v k)).comp (comap_measurable fun (τ : ProductFieldAutomorphism) a => τ a)

theorem group_preserves_bilinear_form : intermediate_field_continuity := by
  intro ι _ p
  refine ⟨fun hp => ⟨(exists_integer_basis_of_coeff_bound hp).neBot_iff.2 fun {g} hg => ?_, exists_bezout_on_zero_locus hp, fun S => ⟨(exists_integer_basis_of_coeff_bound hp).mem_iff.trans ?_, (exists_integer_basis_of_coeff_bound hp).frequently_iff.trans ?_⟩⟩,
    fun ρ β S h => ?_, fun _ => eval_refinement_comp_aut, ⟨?_, fun τ => solution_locus_transport τ p⟩, fun ψ => ⟨fun τ z => mat_100 (norm_nonneg _) (norm_nonneg _) ψ.t.2,
      fun τ => measurable_log_max_norm_sub_log_scaled_max (continuous_eval_of_family _).measurable (continuous_eval_of_family _).measurable _, fun x => ?_, fun τ z h => ?_⟩⟩
  · by_contra n
    exact hg (exists_bezout_on_zero_locus hp g fun x hx => by_contra fun e => n ⟨x, hx, e⟩)
  · exact exists_congr fun g => and_congr_right fun _ => ⟨fun h x a b => h ⟨a, b⟩, fun h x a => h x a.1 a.2⟩
  · exact forall₂_congr fun g _ => exists_congr fun x => and_comm
  · obtain ⟨y, hy, d⟩ := exists_complementary_rank_minor (T := ev β '' S) fun v wed_100 => h v fun x hx => by
      simpa [ev] using wed_100 _ ⟨x, hx, rfl⟩
    choose x hx e using hy
    exact ⟨x, hx, by rwa [funext e]⟩
  · have : period_solution_locus p = ⋂ g ∈ p, {x | eval x g = 0} := Set.ext fun x => by rw [mem_iInter₂]; exact mem_zero_locus_iff
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (MvPolynomial.continuous_eval g) continuous_const
  · simp only [bounded_correction_condition.at, eval_refinement_comp_aut]
    exact measurable_log_max_norm_sub_log_scaled_max (measurable_aut_comp _) (measurable_aut_comp _) _
  · have e : 0 < max ‖ev (exists_ring_maps_with_nilpotent_images τ ψ.a) z‖ ‖ev (exists_ring_maps_with_nilpotent_images τ ψ.b) z‖ := by
      by_contra n
      obtain ⟨a, b⟩ := max_le_iff.1 (not_lt.1 n)
      refine h (funext fun k => ?_)
      cases k with
      | inl k => exact congrFun (norm_le_zero_iff.1 a) k
      | inr k => exact congrFun (norm_le_zero_iff.1 b) k
    have coeff_add_2 := (continuous_eval_of_family (exists_ring_maps_with_nilpotent_images τ ψ.a)).norm
    have valuation_det_le_of_span := (continuous_eval_of_family (exists_ring_maps_with_nilpotent_images τ ψ.b)).norm
    exact ((coeff_add_2.max valuation_det_le_of_span).continuousAt.log e.ne').sub (((continuous_const.mul coeff_add_2).max valuation_det_le_of_span).continuousAt.log
      ((mul_pos (Real.exp_pos _) e).trans_le (low (norm_nonneg _) ψ.t.2)).ne')

end Ana_100.ContinuousMeasurability.MeasureContinuity
