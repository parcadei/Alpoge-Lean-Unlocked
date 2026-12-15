import P.TopDifferentialForm_M12723

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open MvPolynomial Module

namespace tangent_dimension_le_one

variable {F : Type} [Field F]

def ternary_linear_form (g : Fin 3 → F) : (Fin 3 → F) →ₗ[F] F :=
  ∑ l, g l • LinearMap.proj l

theorem ternary_pairing_eq_sum (g v : Fin 3 → F) : ternary_linear_form g v = ∑ l, g l * v l := by
  simp [ternary_linear_form, LinearMap.sum_apply]

theorem finrank_ker_le_two {g : Fin 3 → F} (hg : g ≠ 0) : finrank F (LinearMap.ker (ternary_linear_form g)) ≤ 2 := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (ternary_linear_form g)
  rw [Module.finrank_fin_fun] at hsum
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hg
  have eva_108 : LinearMap.range (ternary_linear_form g) ≠ ⊥ := by
    intro h
    have hmem : ternary_linear_form g (Pi.single c 1) ∈ LinearMap.range (ternary_linear_form g) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, ternary_pairing_eq_sum] at hmem
    simp [Pi.single_apply] at hmem
    exact hc hmem
  have hpos : 0 < finrank F (LinearMap.range (ternary_linear_form g)) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact eva_108 (Submodule.finrank_eq_zero.mp h0)
  omega

theorem gradient_ne_zero_of_eval_eq_zero {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : ternary_polynomial_condition_1 Λ G) (hz : z ≠ 0) (h0 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have key : ∀ p : MvPolynomial (Fin 3) F,
      aeval (algebraMap F (AlgebraicClosure F) ∘ z) p = algebraMap F (AlgebraicClosure F) (eval z p) := by
    intro p
    rw [aeval_def, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  have hP : algebraMap F (AlgebraicClosure F) ∘ z ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congrFun h i
    simpa using this
  obtain ⟨c, hc, -⟩ := hG _ hP (by rw [key, h0, map_zero])
  intro h
  apply hc
  rw [key, congrFun h c, Pi.zero_apply, map_zero]

end tangent_dimension_le_one

open tangent_dimension_le_one in
theorem tangent_dim_le_one : tangent_dimension_le_one := by
  intro N F _ Λ G z q y hhom hG h0 htan hli
  have hz : z ≠ 0 := by
    have := hli.ne_zero 0
    simpa using this
  set g : Fin 3 → F := fun i => eval z (pderiv i G) with hg
  have hgne : g ≠ 0 := gradient_ne_zero_of_eval_eq_zero hG hz h0
  have hmem : ∀ i, (Fin.cons z y : Fin (q + 1) → Fin 3 → F) i ∈ LinearMap.ker (ternary_linear_form g) := by
    intro i
    rw [LinearMap.mem_ker, ternary_pairing_eq_sum]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h_loc_7119 := congrArg (eval z) hhom.sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, map_nsmul, h0, smul_zero] at h_loc_7119
      simpa [hg, mul_comm] using h_loc_7119
    · have := htan j ()
      simpa [hg, mul_comm, coe_aeval_eq_eval] using this
  let v : Fin (q + 1) → LinearMap.ker (ternary_linear_form g) := fun i => ⟨_, hmem i⟩
  have wed_100 : LinearIndependent F v := by
    apply LinearIndependent.of_comp (LinearMap.ker (ternary_linear_form g)).subtype
    exact hli
  have hcard := wed_100.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have := finrank_ker_le_two hgne
  omega

end w_arith.witt_homogeneous_certificate.discriminant_error_bound
