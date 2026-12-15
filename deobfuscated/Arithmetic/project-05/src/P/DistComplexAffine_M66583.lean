module
public import P.FractionalLinearDifference_M62941

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Complex w_arith.V.EffectiveForm_1 IntegralPolynomialModules

private theorem dist_complex_affine (c b z w : ℂ) : dist (c * z + b) (c * w + b) = ‖c‖ * dist z w := by
  rw [dist_eq, dist_eq, ← norm_mul]
  congr 1
  ring

private theorem preimage_line_complex_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) {p q e : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) : ∃ a' b' c' : ℝ, (a' ≠ 0 ∨ b' ≠ 0) ∧
      (fun z ↦ a * z + b) ⁻¹' complex_region_1 p q e = complex_region_1 a' b' c' := by
  refine ⟨p * a.re + q * a.im, q * a.re - p * a.im, e - p * b.re - q * b.im, ?_, ?_⟩
  · by_contra! h0
    have hn : normSq a ≠ 0 := (normSq_pos.2 ha).ne'
    rcases hpq with hp | hq
    · refine hp ((mul_eq_zero.1 (?_ : p * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.re * h0.1 - a.im * h0.2
    · refine hq ((mul_eq_zero.1 (?_ : q * normSq a = 0)).resolve_right hn)
      rw [normSq_apply]
      linear_combination a.im * h0.1 + a.re * h0.2
  · ext z
    simp only [Set.mem_preimage, complex_region_1, Set.mem_ofPred_eq, add_re, mul_re, add_im, mul_im]
    constructor <;> intro h <;> linear_combination h

private theorem preimage_sphere_complex_affine {a : ℂ} (ha : a ≠ 0) (b u₀ : ℂ) (r : ℝ) :
    (fun z ↦ a * z + b) ⁻¹' Metric.sphere u₀ r = Metric.sphere ((u₀ - b) / a) (r / ‖a‖) := by
  ext z
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hz : a * z + b - u₀ = a * (z - (u₀ - b) / a) := by
    field_simp
    ring
  simp only [Set.mem_preimage, Metric.mem_sphere, dist_eq, hz, norm_mul]
  rw [eq_div_iff hn.ne', mul_comm]

private theorem complex_lattice_condition.metric_condition_preimage_complex_affine {Γ : Set ℂ} (hΓ : complex_lattice_condition Γ)
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) : complex_lattice_condition ((fun z ↦ a * z + b) ⁻¹' Γ) := by
  rcases hΓ with ⟨p, q, e, hpq, rfl⟩ | ⟨u₀, r, hr, rfl⟩
  · obtain ⟨a', b', c', hab, hpre⟩ := preimage_line_complex_affine ha b (e := e) hpq
    exact Or.inl ⟨a', b', c', hab, hpre⟩
  · rw [preimage_sphere_complex_affine ha]
    exact Or.inr ⟨_, _, div_pos hr (norm_pos_iff.2 ha), rfl⟩

private theorem mul_bound_sq_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g * G (g * g) ≤ G' g := by
  have hG := hL.1
  have hsq : g * g ≤ G^[1] g := hG.mat_101 (i := 0) le_rfl le_rfl
  exact hL.le (hG.mat_101 (hG.le_iterate_of_growth 2 g) (hG.apply_le_iterate_succ hsq)) (by norm_num)

theorem dedekind_lift_estimate : field_uniformity_condition := by
  intro G G' hL hN g S p hS hB hcol
  obtain ⟨hinj, hpS, hpd⟩ := hB
  obtain ⟨t, ht, hdt⟩ := hpd 0 1
  have hd : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  set c := (p 1 - p 0)⁻¹ with h_arg_3144
  have hc : c ≠ 0 := inv_ne_zero hd
  have hct : ‖c‖ * t = 1 := by
    rw [← hdt, dist_comm, dist_eq, h_arg_3144, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]
  have uniform_point_valuation_bound : ‖c‖ = (t : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left hct
  set σ : ℂ → ℂ := fun z ↦ c * z + -(c * p 0) with hσ
  have h_loc_6959 (z w : ℂ) : dist (σ z) (σ w) = ‖c‖ * dist z w := dist_complex_affine c _ z w
  have h_inj_80 : σ.Injective := fun z w h ↦ mul_left_cancel₀ hc (add_right_cancel h)
  have down {k : ℕ} {z w : ℂ} (h : distance_condition k z w) : distance_condition (k * g) (σ z) (σ w) := by
    obtain ⟨s, hs, module_condition_of_valuation_and_aut⟩ := h
    refine ⟨s / t, hs.hol_100 ht, ?_⟩
    rw [h_loc_6959, module_condition_of_valuation_and_aut, uniform_point_valuation_bound]
    push_cast
    ring
  have up {k : ℕ} {z w : ℂ} (h : distance_condition k (σ z) (σ w)) : distance_condition (g * k) z w := by
    obtain ⟨s, hs, module_condition_of_valuation_and_aut⟩ := h
    refine ⟨t * s, ht.mul hs, ?_⟩
    rw [h_loc_6959] at module_condition_of_valuation_and_aut
    push_cast
    rw [← module_condition_of_valuation_and_aut, ← mul_assoc, mul_comm (t : ℝ), hct, one_mul]
  have hS' : complex_set_condition_1 (σ '' S) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := hS z hz w hw
    refine ⟨q / t, ?_⟩
    rw [← dist_eq, h_loc_6959, dist_eq, hq, uniform_point_valuation_bound]
    push_cast
    ring
  have hB' : bounded_polynomial_configuration (g * g) (σ '' S) (σ ∘ p) :=
    ⟨h_inj_80.comp hinj, fun i ↦ ⟨p i, hpS i, rfl⟩, fun i j ↦ down (hpd i j)⟩
  have h₀ : (σ ∘ p) 0 = 0 := add_neg_cancel _
  have h₁ : (σ ∘ p) 1 = 1 := by
    change c * p 1 + -(c * p 0) = 1
    rw [← mul_neg, ← mul_add, ← sub_eq_add_neg, h_arg_3144, inv_mul_cancel₀ hd]
  have h₂ : ((σ ∘ p) 2).im ≠ 0 := by
    intro has_fderiv_at_im_of_has_deriv_at
    refine hcol ((collinear_iff_of_mem (Set.mem_insert _ _)).2 ⟨p 1 - p 0, ?_⟩)
    have com_102 : (σ ∘ p) 2 = c * (p 2 - p 0) := by
      change c * p 2 + -(c * p 0) = _
      ring
    have twisted_real_part_cosine_bound : (((σ ∘ p) 2).re : ℂ) = c * (p 2 - p 0) := by
      rw [← com_102]
      exact Complex.ext (by simp) (by simpa using has_fderiv_at_im_of_has_deriv_at.symm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨((σ ∘ p) 2).re, ?_⟩⟩
    rw [vadd_eq_add, Complex.real_smul, twisted_real_part_cosine_bound, h_arg_3144]
    field_simp
    ring
  have back {T U : Set ℂ} (hU : bounded_tuple_condition (G (g * g)) U (σ ∘ p)) (hTU : ∀ z ∈ T, σ z ∈ U) :
      bounded_tuple_condition (G' g) T p :=
    fun z hz i ↦ (up (hU _ (hTU z hz) i)).mono (mul_bound_sq_le_lift hL g)
  obtain h_loc_19040 | ⟨Γ, hΓ, ⟨e, he⟩, h_loc_19040⟩ := hN (g * g) (σ '' S) (σ ∘ p) hS' hB' h₀ h₁ h₂
  · exact Or.inl (back h_loc_19040 fun z hz ↦ ⟨z, hz, rfl⟩)
  · exact Or.inr ⟨σ ⁻¹' Γ, hΓ.metric_condition_preimage_complex_affine hc _, ⟨e, he⟩,
      back h_loc_19040 fun z hz ↦ ⟨⟨z, hz.1, rfl⟩, hz.2⟩⟩

end Corollaries_1.NumberFieldPolynomials_4
