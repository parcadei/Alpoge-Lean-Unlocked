import P.AlgebraicIndependentOfAdjoinEqTop_M80026
import P.SelfDualLatticeConditions_M60840

open Module Matrix ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData
open int_106 hiding Alg_100
open NumberFieldTower_1 (Alg_100)
open scoped InnerProductSpace
noncomputable section
namespace finite_place_sum

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Equ_100} [NumberField M] {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100}

theorem SelfDualLatticeConditions.low {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {l : ℕ} {L : AddSubgroup (auxiliary_index_type n)}
    (h : SelfDualLatticeConditions Φ l L) {a : auxiliary_index_type n} (ha : a ∈ NondegenerateAdjointRepresentation n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := exists_integer_pairing ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change index_bilinear_form n _ _ = index_bilinear_form n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem SelfDualLatticeConditions.exists_integer_basis_of_coeff_bound {Φ : compatible_group_actions M →* AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {l : ℕ} {L : AddSubgroup (auxiliary_index_type n)}
    (h : SelfDualLatticeConditions Φ l L) : ∃ T : auxiliary_index_type n ≃ₗ[ℚ] auxiliary_index_type n,
      (∀ a b, auxiliary_polynomial_substitution_1 (T a) (T b) = auxiliary_polynomial_substitution_1 a b) ∧ ∀ a, T a ∈ L ↔ a ∈ NondegenerateAdjointRepresentation n := by
  have hl := h.ne
  have analytic_at_of_local_condition : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ NondegenerateAdjointRepresentation n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := exists_symplectic_lattice_frame (β := index_bilinear_form n) (Λ := L) pairing_skew_symmetric (fun x hx =>
    eq_zero_of_basis_substitution (polynomial_index_basis n) fun i => by
      have := hx _ (m _ (matrix_term_mem i))
      rw [map_nsmul, pairing_skew_symmetric] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (polynomial_index_basis n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ analytic_at_of_local_condition, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (matrix_term_mem i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.algebraic_independent_of_adjoin_eq_top pairing_skew_symmetric) sp
  have c := Fintype.card_congr ((polynomial_index_basis n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (polynomial_index_basis n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (polynomial_index_basis n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (polynomial_index_basis n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (index_bilinear_form n).comp T T = index_bilinear_form n := LinearMap.BilinForm.ext_basis (polynomial_index_basis n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.eva_110]
      simp [index_bilinear_form, polynomial_index_basis, auxiliary_polynomial_substitution_1]
    · rw [t1, t2, G.unflatten_column]
      simp [index_bilinear_form, polynomial_index_basis, auxiliary_polynomial_substitution_1, Pi.single_apply, eq_comm]
    · rw [t2, t1, pairing_skew_symmetric, G.unflatten_column]
      simp [index_bilinear_form, polynomial_index_basis, auxiliary_polynomial_substitution_1, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.elliptic_quotient_parameter]
      simp [index_bilinear_form, polynomial_index_basis, auxiliary_polynomial_substitution_1])
  replace k : ∀ a b, auxiliary_polynomial_substitution_1 (T a) (T b) = auxiliary_polynomial_substitution_1 a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_lattice_iff_integral_coords.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [product_basis_repr, Sum.elim_inl, ← (auxiliary_substitution_basis a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (auxiliary_substitution_basis a i).2] at hz
      exact ⟨-z, by rw [product_basis_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (polynomial_index_basis n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_lattice_iff_integral_coords.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end finite_place_sum

end
