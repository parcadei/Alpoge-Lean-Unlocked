import P.MonicSpecializationBound_M82119
import P.IntegralConditionOfDvd_M51775

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.explicit_inequalities_dedekind_condition

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem eq_zero_of_sym_vanishes {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem etale_chart_vanishing (he : CompatibleSelfAdjointProjection Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  eq_zero_of_sym_vanishes fun y => by rw [← he.adjoint]; exact h y

theorem exists_rational_smul_outside_lattice {v : auxiliary_index_type (Fin g)} (wed_100 : v ≠ 0) : ∃ s : ℚ, s • v ∉ NondegenerateAdjointRepresentation (Fin g) := by
  by_contra! h
  apply wed_100
  have mat_110 : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact mat_110 _ fun s => (h s).1 i trivial
  · exact mat_110 _ fun s => (h s).2 i trivial

theorem exists_outside_lattice_span (he : CompatibleSelfAdjointProjection Ω e) {U : Submodule ℚ (auxiliary_index_type (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (chain_of_injective_reindexing '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l') ∧ ∃ u : auxiliary_index_type (Fin g), u ∉ NondegenerateAdjointRepresentation (Fin g) ∧ e (chain_of_injective_reindexing u) = 0 := by
  classical
  have h_mem_1344 : ∀ u ∈ U, e (chain_of_injective_reindexing u) = chain_of_injective_reindexing u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have ske_100 : ∀ x, (∀ u ∈ U, sym (chain_of_injective_reindexing u) x = 0) → ∀ w ∈ Submodule.span ℝ (chain_of_injective_reindexing '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [AdjointGeneratingTriple.sym_add_left_2, ha, hb, add_zero]
    | smul t a _ ha => rw [AdjointGeneratingTriple.sym_smul_left, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (chain_of_injective_reindexing u) x = 0) → e x = 0 := fun x hx =>
    etale_chart_vanishing he fun y => ske_100 x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (auxiliary_index_type (Fin g)) := LinearMap.mk₂ ℚ auxiliary_polynomial_substitution_1 substitution_add_left
    (fun c a b => by rw [substitution_smul_left, smul_eq_mul]) substitution_add_right (fun c a b => by rw [auxiliary_substitution_smul_right, smul_eq_mul])
  have hB : ∀ a b, B a b = auxiliary_polynomial_substitution_1 a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [auxiliary_substitution_skew_1, hab, neg_zero]
  have zero : ∀ v : auxiliary_index_type (Fin g), (∀ u ∈ U, auxiliary_polynomial_substitution_1 u v = 0) → e (chain_of_injective_reindexing v) = 0 := fun v wed_100 =>
    kill _ fun u hu => by rw [sym_reindex_eq_substitution, wed_100 u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (geometric_differential_injective_1 (by
        show chain_of_injective_reindexing (x : auxiliary_index_type (Fin g)) = chain_of_injective_reindexing 0
        rw [indexing_zero, ← h_mem_1344 _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : auxiliary_polynomial_substitution_1 u x = 0))))
  have dec : ∀ a, ∃ b, e (chain_of_injective_reindexing a) = chain_of_injective_reindexing b := fun a => by
    obtain ⟨u, hu, v, wed_100, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [reindex_add, map_add, h_mem_1344 u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 wed_100) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, wed_100, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := exists_rational_smul_outside_lattice v₀
  refine ⟨?_, s • v, hs, by rw [reindex_smul_1, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 wed_100) w hw, smul_zero]⟩
  have theta_addition_condition_of_plane_curve : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (exists_kernel_vector_or_bounded_multiplier l) = exists_kernel_vector_or_bounded_multiplier l' := fun l => by
    obtain ⟨b, hb⟩ := dec (lattice_pair_index_1 l)
    obtain ⟨n, n₀, hn⟩ := exists_nonzero_multiple_mem b
    obtain ⟨l', hl'⟩ := mem_lattice_range_iff.1 hn
    exact ⟨n, n₀, l', by rw [← reindex_lattice_embedding, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← reindex_nsmul_1, hl', reindex_lattice_embedding]⟩
  choose n hn m hm using theta_addition_condition_of_plane_curve
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, AdjointGeneratingTriple.period_pair_smul_1, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [AdjointGeneratingTriple.lattice_embedding_zero]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [AdjointGeneratingTriple.weierstrass_p_add, AdjointGeneratingTriple.weierstrass_p_add, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [AdjointGeneratingTriple.period_pair_smul_1, AdjointGeneratingTriple.period_pair_smul_1, map_smul, smul_comm, hk]⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting.explicit_inequalities_dedekind_condition
